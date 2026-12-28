module

public import YauGap.Sampling.LocalAbsorptionMeanDefect
public import YauGap.Hodge.ZonalPowers
public import YauGap.Limit.GluedGreenDistribution

@[expose] public section

namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge YauGap.Harmonic
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal Gradient

variable {n : ℕ} {M : Set (E (n+2))}

/-- The actual spherical Laplacian of a compact test vanishes off its
closed ambient support. -/
theorem local_roundLaplacian_zero_off_support (φ : E (n+2)→ℝ) {q : E (n+2)}
    (hq : q∉tsupport φ) : roundLaplacian φ q=0 := by
  have hEq : φ=ᶠ[𝓝 q] fun _=>0 := notMem_tsupport_iff_eventuallyEq.mp hq
  have hG : roundGradient φ=ᶠ[𝓝 q] fun _=>0 := by
    filter_upwards [isClosed_tsupport φ |>.isOpen_compl.mem_nhds hq] with x hx
    have hF := fderiv_of_notMem_tsupport ℝ hx
    simp [roundGradient,roundProjection,gradient,hF]
  unfold roundLaplacian sphereDivergence
  rw [hG.fderiv_eq]
  simp

/-- Local distributions only depend on the literal profile values on
the region where the test is supported, on both measures. -/
theorem localAbsorptionDistribution_congr (μ : Measure (E (n+2))) {γ : ℝ}
    (hμ : ∀ᵐ y ∂μ,y∈unitSphere n) {U V : Set (E (n+2))}
    {Z W : E (n+2)→ℝ} (hD : localAbsorptionDistribution μ γ U Z)
    (hVU : V⊆U) (hEq : EqOn W Z (V∩unitSphere n)) :
    localAbsorptionDistribution μ γ V W := by
  intro φ hφ hSup
  have h := hD φ hφ (hSup.trans hVU)
  have hS : (∫ y,W y*roundLaplacian φ y ∂sphereVolume n)=
      ∫ y,Z y*roundLaplacian φ y ∂sphereVolume n := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n+1] : Measure (E (n+2)))) (isCompact_unitSphere n).measurableSet] with y hy
    by_cases ht : y∈tsupport φ
    · rw [hEq ⟨hSup ⟨ht,hy⟩,hy⟩]
    · rw [local_roundLaplacian_zero_off_support φ ht,mul_zero,mul_zero]
  have hM : (∫ y,W y*φ y ∂μ)=∫ y,Z y*φ y ∂μ := by
    apply integral_congr_ae
    filter_upwards [hμ] with y hy
    by_cases ht : y∈tsupport φ
    · rw [hEq ⟨hSup ⟨ht,hy⟩,hy⟩]
    · rw [show φ y=0 from not_not.mp (fun hn=>ht (subset_tsupport φ hn)),mul_zero,mul_zero]
  rw [hS,hM,h]

theorem localAbsorptionDistribution_restrict_measure (μ : Measure (E (n+2))) {γ : ℝ}
    (hμ : ∀ᵐ y ∂μ,y∈unitSphere n) {U V : Set (E (n+2))}
    {Z : E (n+2)→ℝ} (hD : localAbsorptionDistribution μ γ U Z)
    (hVU : V⊆U) (hV : MeasurableSet V) :
    localAbsorptionDistribution (μ.restrict V) γ V Z := by
  intro φ hφ hSup
  rw [hD φ hφ (hSup.trans hVU)]
  congr 1
  rw [←integral_indicator hV]
  apply integral_congr_ae
  filter_upwards [hμ] with y hy
  by_cases hm : y∈V
  · rw [indicator_of_mem hm]
  · rw [indicator_of_notMem hm]
    have hOff : y∉tsupport φ := fun h=>hm (hSup ⟨h,hy⟩)
    rw [show φ y=0 from not_not.mp (fun hn=>hOff (subset_tsupport φ hn)),mul_zero]

/-- The actual smooth-test distribution is homogeneous in its profile. -/
theorem localAbsorptionDistribution_const_mul (μ : Measure (E (n+2))) {γ : ℝ}
    {U : Set (E (n+2))} {Z : E (n+2)→ℝ}
    (hD : localAbsorptionDistribution μ γ U Z) (a : ℝ) :
    localAbsorptionDistribution μ γ U (fun y=>a*Z y) := by
  intro φ hφ hSup
  simp_rw [mul_assoc,integral_const_mul]
  rw [hD φ hφ hSup]
  ring

end YauGap.Sampling
