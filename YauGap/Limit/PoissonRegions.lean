module

public import YauGap.Limit.Poisson
public import YauGap.Limit.PoissonSeparation
public import YauGap.Geometry.ReillyRegionStokes

@[expose] public noncomputable section

open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open Filter Function InnerProductSpace MeasureTheory Metric Set

namespace YauGap.Limit

open Harmonic Geometry Separation

variable {n : ℕ} {M : Set (E (n + 2))} {c : Round n → Bool}

/-- Nullity of the interface identifies the two-sided volume in Stokes with the volume
used by the variational problem. -/
theorem sphereVolume_eq_twoSided (hM : Hypersurface M) :
    (μHE[n + 1] : Measure (E (n + 2))).restrict (sphere 0 1 \ M) = sphereVolume n := by
  have hS : sphere (0 : E (n + 2)) 1 = unitSphere n := by
    ext x
    simp [unitSphere]
  rw [hS, Set.sdiff_eq_compl_inter, ← Measure.restrict_restrict hM.1.measurableSet.compl]
  exact sphereVolume_restrict_compl_interface hM

private theorem sphereTest_derivative_eq_roundInner
    {q B : E (n + 2)} {φ : E (n + 2) → ℝ} (hB : ⟪q, B⟫_ℝ = 0) :
    fderiv ℝ φ q B = ⟪B, roundGradient φ q⟫_ℝ := by
  have hB' := hB
  rw [real_inner_comm] at hB'
  rw [← inner_gradient_left, roundGradient, roundProjection, inner_sub_right,
    real_inner_smul_right, hB', mul_zero, sub_zero, real_inner_comm]

/-- From the exact weak Poisson problem and a smooth representative of its gradient
on each region, one obtains both the regular source and the outward normal charge. -/
theorem ae_spherePoissonJet_sources
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {G : Lp ℝ 2 (surfaceMeasure M)} {u : sphereMeanZeroSpace n}
    (hu : IsSpherePoissonJet G u)
    {B : Bool → E (n + 2) → E (n + 2)}
    (hB : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (B s) q)
    (hTan : ∀ s q, ‖q‖ = 1 → ⟪q, B s q⟫_ℝ = 0)
    (hgradient : glueSphereRegions M c B
      =ᵐ[sphereVolume n] (sideGradientL2 (unitSphere n) u.val : E (n + 2) → E (n + 2))) :
    glueSphereRegions M c (sphereDivergence ∘ B)
      =ᵐ[sphereVolume n] (fun _ => spherePoissonCompensation G) ∧
    sphereRegionJump M c B =ᵐ[surfaceMeasure M] G := by
  let P := glueSphereRegions M c B
  let D := glueSphereRegions M c (sphereDivergence ∘ B)
  let J := sphereRegionJump M c B
  let μ := sphereVolume n
  let η := surfaceMeasure M
  let : IsFiniteMeasure μ := finite_sphereVolume n
  let : IsFiniteMeasure η := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hVolume := sphereVolume_eq_twoSided hM
  have hC (s : Bool) : ContinuousOn (B s) (closure (region M c s)) :=
    fun q hq => (hB s q hq).continuousAt.continuousWithinAt
  have hCD (s : Bool) : ContinuousOn (sphereDivergence (B s)) (closure (region M c s)) :=
    fun q hq => (continuousAt_sphereDivergence_of_contDiffAt ((hB s q hq).of_le (by simp))).continuousWithinAt
  have hD : Integrable D μ := by
    change Integrable D (sphereVolume n)
    rw [← hVolume]
    exact integrableOn_glueSphereRegions hM hc hCD
  have hMC (s : Bool) : M ⊆ closure (region M c s) := by
    rw [hc.region_closure hM s]
    exact subset_union_right
  have hJC : ContinuousOn J M :=
    (((hC false).mono (hMC false)).sub ((hC true).mono (hMC true))).inner
      (continuousOn_outwardSphereNormal hM hc)
  have hJ : Integrable J η := surface_integrable_of_continuousOn hM hJC
  have hG : Integrable G η := MemLp.integrable (by norm_num) (Lp.memLp G)
  have hP : ∀ᵐ q ∂μ, ⟪q, P q⟫_ℝ = 0 := by
    filter_upwards [ae_restrict_mem (μ := (μHE[n + 1] : Measure (E (n + 2))))
      (isCompact_unitSphere n).measurableSet] with q hq
    classical
    by_cases hs : q ∈ region M c false
    · simpa [P, glueSphereRegions, hs] using hTan false q hq
    · simpa [P, glueSphereRegions, hs] using hTan true q hq
  have heq := ae_sources_eq_of_spherePoisson_tests hM hD
    (integrable_const (spherePoissonCompensation G)) (hJ.neg) (hG.neg) (by
      intro φ hφ hcs
      obtain ⟨K, hK⟩ := hφ.continuous.bounded_above_of_compact_support hcs
      have hφD := hD.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all μ hK)
      have hφP : Integrable
          (fun q => ⟪sideGradientL2 (unitSphere n) u.val q, roundGradient φ q⟫_ℝ) μ := by
        change Integrable (fun q => ⟪sideGradientL2 (unitSphere n) u.val q, roundGradient φ q⟫_ℝ)
          (sphereVolume n)
        rw [← sideMeasure_unitSphere]
        refine (L2.integrable_inner (𝕜 := ℝ) (sideGradientL2 (unitSphere n) u.val)
          (sideGradientL2 (unitSphere n) (sideJetL2 (unitSphere n) φ hφ))).congr ?_
        filter_upwards [sideGradientL2_sideJetL2_ae (D := unitSphere n) φ hφ] with q hq
        rw [hq]
      have hφEq : (sphereDivergenceTest P D φ) =ᵐ[μ]
          (fun q => φ q * D q + ⟪sideGradientL2 (unitSphere n) u.val q, roundGradient φ q⟫_ℝ) := by
        filter_upwards [hP, hgradient] with q hq hgrad
        rw [sphereDivergenceTest, sphereTest_derivative_eq_roundInner hq]
        rw [show P q = sideGradientL2 (unitSphere n) u.val q from hgrad]
      have hStokes := integral_sphereRegions_stokes hM hc hB hTan hφ
      change (∫ q, sphereDivergenceTest P D φ q
        ∂(μHE[n + 1] : Measure (E (n + 2))).restrict (sphere 0 1 \ M)) =
        ∫ q, φ q * J q ∂η at hStokes
      rw [hVolume, integral_congr_ae hφEq, integral_add hφD hφP, hu φ hφ] at hStokes
      simp only [Pi.neg_apply, mul_neg, integral_neg]
      rw [integral_mul_const]
      have hGφ : (∫ x, φ x * G x ∂η) = ∫ x, G x * φ x ∂η := by
        simp only [mul_comm]
      rw [hGφ, mul_comm (∫ x, φ x ∂sphereVolume n)]
      linarith)
  refine ⟨heq.1, ?_⟩
  filter_upwards [heq.2] with q hq
  exact neg_injective hq

end YauGap.Limit
