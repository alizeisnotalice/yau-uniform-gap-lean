module

public import YauGap.Hodge.CoexactLimit

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

def vectorLpMeasureIso {μ ν : Measure (LocalAmbient n)} (h : μ = ν) :
    Lp (LocalAmbient n) 2 μ ≃ₗᵢ[ℝ] Lp (LocalAmbient n) 2 ν := by
  subst ν
  exact LinearIsometryEquiv.refl ℝ _

def vectorLpVolumeIso (n : ℕ) :
    Lp (LocalAmbient n) 2 (sideMeasure (unitSphere n)) ≃ₗᵢ[ℝ]
      Lp (LocalAmbient n) 2 (sphereVolume n) :=
  vectorLpMeasureIso (sideMeasure_unitSphere n)

/-- The L² gradient of a centered scalar H¹ jet, expressed using the whole-sphere
volume measure. -/
def sphereGradientVolume (n : ℕ) :
    sphereMeanZeroSpace n →L[ℝ] Lp (LocalAmbient n) 2 (sphereVolume n) :=
  (vectorLpVolumeIso n).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((sideGradientL2 (unitSphere n)).comp (sphereMeanZeroSpace n).subtypeL)

private theorem vectorLpVolumeIso_ae (p : Lp (LocalAmbient n) 2 (sideMeasure (unitSphere n))) :
    ((vectorLpVolumeIso n) p : LocalAmbient n → LocalAmbient n) =ᵐ[sphereVolume n]
      (p : LocalAmbient n → LocalAmbient n) := by
  have hEq (μ ν : Measure (LocalAmbient n)) (h : μ = ν) (p₀ : Lp (LocalAmbient n) 2 μ) :
      (vectorLpMeasureIso h p₀ : LocalAmbient n → LocalAmbient n) =ᵐ[ν] p₀ := by
    subst ν
    exact EventuallyEq.rfl
  exact hEq _ _ (sideMeasure_unitSphere n) p

theorem sphereGradientVolume_smooth_ae (f : LocalAmbient n → ℝ) (hf : ContDiff ℝ ∞ f) :
    (sphereGradientVolume n (centeredSphereJetIn n (centerSphereTest f hf)) :
      LocalAmbient n → LocalAmbient n) =ᵐ[sphereVolume n] roundGradient f := by
  let d := (∫ q, f q ∂sphereVolume n) / (sphereVolume n).real univ
  let p := sideJetL2 (unitSphere n) (fun q => f q - d) (hf.sub contDiff_const)
  have hIso := vectorLpVolumeIso_ae (sideGradientL2 (unitSphere n) p)
  have hAE : (sideGradientL2 (unitSphere n) p : LocalAmbient n → LocalAmbient n) =ᵐ[sphereVolume n]
      roundGradient (fun q => f q - d) := by
    have h := sideGradientL2_sideJetL2_ae (D := unitSphere n) (fun q => f q - d) (hf.sub contDiff_const)
    exact h.filter_mono (ae_mono (le_of_eq (sideMeasure_unitSphere n).symm))
  refine (hIso.trans hAE).trans (Eventually.of_forall fun q => ?_)
  exact roundGradient_sub_const (hf.differentiable (by simp)) d q

/-- Strong limits of centered smooth gradient jets determine centered scalar
H¹ limits. Coercivity gives a continuous inverse on the gradient range. -/
theorem exists_centeredJet_limit_of_tendsto_gradients
    {A : ℕ → sphereMeanZeroSpace n} {g : Lp (LocalAmbient n) 2 (sphereVolume n)}
    (hA : Tendsto (fun j => sphereGradientVolume n (A j)) atTop (𝓝 g)) :
    ∃ p : sphereMeanZeroSpace n, Tendsto A atTop (𝓝 p) ∧ sphereGradientVolume n p = g := by
  let G := sphereGradientVolume n
  obtain ⟨c, hc, hco⟩ := sphereMeanZero_coercive n
  have hco' (p : sphereMeanZeroSpace n) : c * ‖p‖ ^ 2 ≤ ‖G p‖ ^ 2 := by
    have hh := hco p
    rw [variationForm_apply, real_inner_self_eq_norm_sq, mul_assoc, ← pow_two] at hh
    change c * ‖p‖ ^ 2 ≤ ‖(vectorLpVolumeIso n) (sideGradientL2 (unitSphere n) p.val)‖ ^ 2
    rwa [LinearIsometryEquiv.norm_map]
  have hnorm (p : sphereMeanZeroSpace n) : Real.sqrt c * ‖p‖ ≤ ‖G p‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hc.le]
    exact hco' p
  have hC : CauchySeq A := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hA.cauchySeq) (Real.sqrt c * ε) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    have hh := hN i hi j hj
    rw [dist_eq_norm] at hh
    change ‖G (A i) - G (A j)‖ < Real.sqrt c * ε at hh
    rw [← map_sub G] at hh
    rw [dist_eq_norm]
    by_contra! hbad
    exact ((hnorm (A i - A j)).trans_lt hh).not_ge
      (mul_le_mul_of_nonneg_left hbad (Real.sqrt_nonneg c))
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hC
  exact ⟨p, hp, tendsto_nhds_unique ((G.continuous.tendsto p).comp hp) hA⟩

/-- The two actual L² components of the Hodge decomposition of a smooth form:
a centered H¹ potential and an H¹ tangent field orthogonal to all gradients. -/
theorem exists_hodge_decomposition_smooth {V : LocalAmbient n → LocalAmbient n}
    (hn : 0 < n) (hV : ContDiff ℝ ∞ V) :
    ∃ (p : sphereMeanZeroSpace n) (z : OneFormJetL2 n), z ∈ oneFormH1 n ∧
      sphereGradientVolume n p + oneFormValueL2 n z = oneFormValueL2 n (oneFormJetL2 V hV) ∧
      ‖z‖ ^ 2 ≤ (∫ q, exteriorEnergy V q ∂sphereVolume n) ∧
      (∀ φ : LocalAmbient n → ℝ, ContDiff ℝ ∞ φ →
        (∫ q, ⟪roundGradient φ q, oneFormValueL2 n z q⟫_ℝ ∂sphereVolume n) = 0) := by
  obtain ⟨A, hW, z, hz, hLim, _, hNorm, hOrth⟩ := exists_coexact_h1_limit hn hV
  let P := fun j => centeredSphereJetIn n (centerSphereTest (A j).val (A j).property)
  let W := fun j q => V q - gradient (A j).val q
  let Z := fun j => oneFormJetL2 (W j) (hW j)
  let u := oneFormValueL2 n (oneFormJetL2 V hV)
  have hSum (j : ℕ) : sphereGradientVolume n (P j) = u - oneFormValueL2 n (Z j) := by
    apply Lp.ext
    have hS : ∀ᵐ q ∂sphereVolume n, q ∈ Metric.sphere (0 : LocalAmbient n) 1 := by
      rw [sphereVolume_eq_hausdorff_restrict]
      exact ae_restrict_mem isClosed_sphere.measurableSet
    filter_upwards [sphereGradientVolume_smooth_ae (A j).val (A j).property,
      oneFormValueL2_smooth_ae hV, oneFormValueL2_smooth_ae (hW j),
      Lp.coeFn_sub u (oneFormValueL2 n (Z j)), hS] with q hGrad hVq hWq hSub hq
    have hq1 : ‖q‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hq
    rw [hSub, Pi.sub_apply]
    change sphereGradientVolume n (P j) q = u q - oneFormValueL2 n (Z j) q
    rw [hGrad, hVq, hWq, radialTangentField_sub]
    change roundGradient (A j).val q =
      radialTangentField V q - (radialTangentField V q - radialTangentField (gradient (A j).val) q)
    rw [sub_sub_cancel, radialTangentField, radialRetraction_eq_self_of_norm_eq_one hq1]
    rfl
  have hGZ : Tendsto (fun j => oneFormValueL2 n (Z j)) atTop (𝓝 (oneFormValueL2 n z)) :=
    ((oneFormValueL2 n).continuous.tendsto z).comp hLim
  have hL := (tendsto_const_nhds (x := u)).sub hGZ
  obtain ⟨p, _, hp⟩ := exists_centeredJet_limit_of_tendsto_gradients
    (hL.congr (fun j => (hSum j).symm))
  exact ⟨p, z, hz, by rw [hp, sub_add_cancel], hNorm, hOrth⟩

end

end YauGap.Hodge
