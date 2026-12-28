module

public import YauGap.Hodge.StressNorm
public import YauGap.Limit.PoissonSeparation

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology ENNReal
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Separation

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n → Bool}

theorem sphereVolume_eq_chamberVolume (hM : Hypersurface M) :
    sphereVolume n = (μHE[n+1] : Measure (LocalAmbient n)).restrict (sphere 0 1 \ M) := by
  rw [← sphereVolume_restrict_compl_interface hM, sphereVolume_eq_hausdorff_restrict,
    Measure.restrict_restrict hM.1.measurableSet.compl,Set.diff_eq,inter_comm]

/-- The actual regular Hessian pairing has the precise L² stress bound against
a smooth test one-form, in the actual sphere volume measure. -/
theorem regularHessianPair_bound (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {f : Bool → LocalAmbient n → ℝ}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (hE : ∀ s q, q ∈ closure (region M c s) → ∀ᶠ y in 𝓝 q, fderiv ℝ (f s) y y=0)
    {V : LocalAmbient n → LocalAmbient n} (hV : ContDiff ℝ ∞ V) :
    |∫ q in sphere 0 1 \ M, glueSphereRegions M c
      (fun s q => covariantTensorPair (gradient (f s)) V q) q ∂μHE[n+1]| ≤
      Real.sqrt (∫ q in sphere 0 1 \ M, glueSphereRegions M c (sphereHessianSquared ∘ f) q ∂μHE[n+1])*
        ‖oneFormJetL2 V hV‖ := by
  let Ω := sphere (0 : LocalAmbient n) 1 \ M
  let μ := (μHE[n+1] : Measure (LocalAmbient n)).restrict Ω
  have hμ : μ=sphereVolume n := (sphereVolume_eq_chamberVolume hM).symm
  let A (s : Bool) (q : LocalAmbient n) := covariantCoordinates (covariantDerivative (gradient (f s)) q)
  let F := glueSphereRegions M c A
  let D := fun q => covariantCoordinates (covariantDerivative V q)
  have hSq (s : Bool) (q : LocalAmbient n) (hq : q ∈ closure (region M c s)) : ‖q‖=1 := by
    have hh := closure_minimal ((region_subset M c s).trans sdiff_subset) isClosed_sphere hq
    simpa only [mem_sphere,dist_zero_right] using hh
  have hF : MemLp F 2 μ := by
    apply memLp_glueSphereRegions hM hc
    intro s q hq
    have hq₁ := hSq s q hq
    have hq₀ : q ≠ 0 := by intro h; simp [h] at hq₁
    have hW : ContDiffAt ℝ ∞ (radialTangentField (gradient (f s))) q := by
      apply contDiffAt_radialTangentField hq₀
      rw [radialRetraction_eq_self_of_norm_eq_one hq₁]
      exact contDiffAt_sphereGradient_of_contDiffAt (hf s q hq)
    exact (continuousAt_covariantCoordinates_local hW).continuousWithinAt
  have hD : MemLp D 2 μ := by
    rw [hμ]
    let L := WithLp.sndL 2 ℝ (LocalAmbient n) (CovariantTensor n)
    exact L.comp_memLp' (memLp_oneFormJetRep hV)
  have hS : ∀ᵐ q ∂μ, q ∈ Ω := ae_restrict_mem (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
  have hFNorm : (∫ q, ‖F q‖^2 ∂μ) =
      ∫ q, glueSphereRegions M c (sphereHessianSquared ∘ f) q ∂μ := by
    apply integral_congr_ae
    filter_upwards [hS] with q hq
    have hq' : q ∈ region M c false ∪ region M c true := by rwa [region_union]
    have hOne (s : Bool) (hqs : q ∈ region M c s) :
        ‖F q‖^2=glueSphereRegions M c (sphereHessianSquared ∘ f) q := by
      dsimp [F]
      rw [eqOn_glueSphereRegions A s hqs,eqOn_glueSphereRegions (sphereHessianSquared ∘ f) s hqs]
      change ‖covariantCoordinates (covariantDerivative (gradient (f s)) q)‖^2=sphereHessianSquared (f s) q
      rw [covariantCoordinates_norm_sq]
      exact covariantGradientEnergy_eq_sphereHessianSquared (hSq s q (subset_closure hqs))
        ((hf s q (subset_closure hqs)).of_le (by simp)) (hE s q (subset_closure hqs))
    exact hq'.elim (hOne false) (hOne true)
  have hDNorm : (∫ q, ‖D q‖^2 ∂μ)≤‖oneFormJetL2 V hV‖^2 := by
    rw [hμ]
    simp only [D,covariantCoordinates_norm_sq]
    exact test_covariantEnergy_l2_le hV
  have hPair : (∫ q, glueSphereRegions M c
      (fun s q => covariantTensorPair (gradient (f s)) V q) q ∂μ) =
        ∫ q, ⟪F q,D q⟫_ℝ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hS] with q hq
    have hq' : q ∈ region M c false ∪ region M c true := by rwa [region_union]
    have hOne (s : Bool) (hqs : q ∈ region M c s) :
        glueSphereRegions M c (fun s q => covariantTensorPair (gradient (f s)) V q) q =
          ⟪F q,D q⟫_ℝ := by
      rw [eqOn_glueSphereRegions (fun s q => covariantTensorPair (gradient (f s)) V q) s hqs]
      change covariantTensorPair (gradient (f s)) V q=⟪glueSphereRegions M c A q,D q⟫_ℝ
      rw [eqOn_glueSphereRegions A s hqs]
      exact covariantTensorPair_eq_inner _ _ _
    exact hq'.elim (hOne false) (hOne true)
  change |∫ q, glueSphereRegions M c (fun s q => covariantTensorPair (gradient (f s)) V q) q ∂μ| ≤ _
  rw [hPair]
  have hh := abs_integral_inner_le_sq hF hD
  rw [hFNorm] at hh
  refine hh.trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have ht := Real.sqrt_le_sqrt hDNorm
  rwa [Real.sqrt_sq (norm_nonneg _)] at ht

end

end YauGap.Hodge
