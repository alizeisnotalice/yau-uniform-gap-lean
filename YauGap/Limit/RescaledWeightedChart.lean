module

public import YauGap.Limit.RescaledSphericalTest
public import YauGap.Limit.RescaledChartTest
public import YauGap.Limit.RescaledPullback

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function InnerProductSpace MeasureTheory Set

namespace YauGap.Limit

open Geometry Harmonic

variable {n : ℕ}

/-- An exact sphere directional test pulled back to a regular coordinate window. The
divergence of the ambient coordinate frame becomes the derivative of its volume Jacobian. -/
theorem integral_sphere_directional_pullback
    {Y : E (n + 1) → E (n + 2)} {U K : Set (E (n + 1))}
    (hY : ContDiff ℝ ∞ Y) (hReg : Area.Regular U Y) (hK : IsCompact K) (hKU : K ⊆ U)
    (hSphere : ∀ x, Y x ∈ unitSphere n)
    {W : E (n + 2) → E (n + 2)} (hW : ContDiff ℝ ∞ W)
    (v : E (n + 1)) (hframe : ∀ x ∈ K, W ∘ Y =ᶠ[𝓝 x] fun y => fderiv ℝ Y y v)
    {φ : E (n + 2) → ℝ} (hφ : ContDiff ℝ ∞ φ) {ψ : E (n + 1) → ℝ}
    (htest : ∀ x ∈ K, φ ∘ Y =ᶠ[𝓝 x] ψ)
    (hsupp : ∀ q ∈ unitSphere n \ Y '' K, φ =ᶠ[𝓝 q] 0)
    {A B : E (n + 2) → ℝ}
    (hA : AEStronglyMeasurable A (sphereVolume n)) (hB : AEStronglyMeasurable B (sphereVolume n)) :
    (∫ q, B q * φ q + A q * (fderiv ℝ φ q (W q) + φ q * sphereDivergence W q)
      ∂sphereVolume n) =
      ∫ x in K, B (Y x) * ψ x * Area.jacobian Y x + A (Y x) *
        (fderiv ℝ ψ x v * Area.jacobian Y x + ψ x * fderiv ℝ (Area.jacobian Y) x v) := by
  let F (q : E (n + 2)) := B q * φ q + A q * (fderiv ℝ φ q (W q) + φ q * sphereDivergence W q)
  let J := Area.jacobian Y
  have hYKS : Y '' K ⊆ unitSphere n := by
    rintro _ ⟨x, _, rfl⟩
    exact hSphere x
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hWd : Differentiable ℝ W := hW.differentiable (by simp)
  have hYd : Differentiable ℝ Y := hY.differentiable (by simp)
  have hDC : Continuous (sphereDivergence W) := continuous_iff_continuousAt.mpr fun _ =>
    continuousAt_sphereDivergence_of_contDiffAt ((hW.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt)
  have hDP : Continuous (fun q => fderiv ℝ φ q (W q)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply hW.continuous
  have hF : AEStronglyMeasurable F (sphereVolume n) :=
    (hB.mul hφ.continuous.aestronglyMeasurable).add
      (hA.mul ((hDP.add (hφ.continuous.mul hDC)).aestronglyMeasurable))
  have hμ : (sphereVolume n).restrict (Y '' K) =
      (μHE[n + 1] : Measure (E (n + 2))).restrict (Y '' K) :=
    Measure.restrict_restrict_of_subset hYKS
  have hInt : (∫ q in Y '' K, F q ∂sphereVolume n) = ∫ x in K, J x * F (Y x) := by
    rw [hμ]
    refine Area.integral_image hReg hK.measurableSet hKU ?_
    rw [← hμ]
    exact hF.mono_measure Measure.restrict_le_self
  have hF₀ : ∀ᵐ q ∂sphereVolume n, q ∉ Y '' K → F q = 0 := by
    filter_upwards [ae_restrict_mem (μ := (μHE[n + 1] : Measure (E (n + 2))))
      (isCompact_unitSphere n).measurableSet] with q hq hqK
    have h := hsupp q ⟨hq, hqK⟩
    have hv : φ q = 0 := h.self_of_nhds
    rw [show F q = B q * φ q + A q * (fderiv ℝ φ q (W q) + φ q * sphereDivergence W q) from rfl,
      h.fderiv_eq, hv]
    simp
  change (∫ q, F q ∂sphereVolume n) = _
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hF₀, hInt]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (E (n + 1)))) hK.measurableSet] with x hx
  have hFrame := hframe x hx
  have hD₀ : W (Y x) = fderiv ℝ Y x v := hFrame.self_of_nhds
  have hψ₀ : φ (Y x) = ψ x := (htest x hx).self_of_nhds
  have hψd : fderiv ℝ φ (Y x) (W (Y x)) = fderiv ℝ ψ x v := by
    rw [hD₀]
    have hEq := (htest x hx).fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp x (hφd (Y x)) (hYd x)] at hEq
    exact DFunLike.congr_fun hEq v
  have hDiv := sphereDivergence_constant_chart_frame
    ((hY.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt (x := x))
    (Eventually.of_forall hSphere) (hReg.2.2.1 x (hKU hx)) (hWd (Y x)) hFrame
  change J x * (B (Y x) * φ (Y x) +
    A (Y x) * (fderiv ℝ φ (Y x) (W (Y x)) + φ (Y x) * sphereDivergence W (Y x))) = _
  rw [hψ₀, hψd]
  linear_combination (A (Y x) * ψ x) * hDiv

end YauGap.Limit
