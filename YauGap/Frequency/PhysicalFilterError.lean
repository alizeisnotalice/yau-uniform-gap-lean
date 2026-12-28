module

public import YauGap.Frequency.PhysicalFilterNorm
public import YauGap.Normalization.SurfaceBudget

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ENNReal

namespace YauGap.Frequency

open YauGap.Normal Resolvent Intrinsic Normalization

variable {n : ℕ} {M : Set (E (n+2))}

theorem physical_area_reflection_identity (hM : Hypersurface M)
    {κ : ℝ} (hκ : 0≤κ) (t : ℝ) (u : SmoothPhysicalTrace n) :
    (ENNReal.ofReal κ • surfaceMeasure M).real univ *
      reflectionMass hM t u.value u.smooth.continuous =
      κ*‖reflection hM t (u.vec hM)‖^2 := by
  rw [measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal hκ]
  change κ*area M * (‖reflection hM t (u.vec hM)‖^2/area M)=_
  field_simp [(area_pos hM).ne']

theorem actual_scaled_surface_sub_sq (hM : Hypersurface M)
    {κ : ℝ} (hκ : 0≤κ) (u v : SmoothPhysicalTrace n) :
    (∫ x,(u.value x-v.value x)^2 ∂(ENNReal.ofReal κ • surfaceMeasure M)) =
      κ*‖u.vec hM-v.vec hM‖^2 := by
  rw [integral_smul_measure,ENNReal.toReal_ofReal hκ,smul_eq_mul]
  change κ*surfaceMass M (fun x=>u.value x-v.value x)=_
  rw [←surfaceL2_norm_sq hM (u.smooth.sub v.smooth).continuous,
    surfaceL2_sub hM u.smooth.continuous v.smooth.continuous]
  rfl

/-- Exact L² filter stability in the simultaneous selected area measure.
No premise concerning the total selected mass or the norm of the
unfiltered input is imposed. -/
theorem physicalFilter_scaled_error (hM : Hypersurface M) (hn : 0<n)
    {t : ℝ} (ht : 0<t) {κ : ℝ} (hκ : 0≤κ) {p a b : ℕ} (hab : a+b=2*p)
    (u : SmoothPhysicalTrace n) :
    let μ := ENNReal.ofReal κ • surfaceMeasure M
    let f := physicalFilter hM hn ht p a b u
    (∫ x,(f.value x-u.value x)^2 ∂μ) ≤
      ((4:ℝ)^p-1)^2 * (μ.real univ * reflectionMass hM t u.value u.smooth.continuous) := by
  dsimp only
  rw [actual_scaled_surface_sub_sq hM hκ,physical_area_reflection_identity hM hκ]
  have h := physicalFilter_actual_L2_error hM hn ht hab u
  have hp : 0≤(4:ℝ)^p-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hp (norm_nonneg _))).mpr h
  rw [mul_pow] at hs
  calc
    _ ≤ κ*(((4:ℝ)^p-1)^2*‖reflection hM t (u.vec hM)‖^2) :=
      mul_le_mul_of_nonneg_left hs hκ
    _ = _ := by ring

theorem physicalFilter_scaled_error_tendsto (hn : 0<n)
    (M : ℕ → Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (t κ : ℕ → ℝ) (ht : ∀ i,0<t i) (hκ : ∀ i,0≤κ i)
    (u : ℕ → SmoothPhysicalTrace n) {p a b : ℕ} (hab : a+b=2*p)
    (hRef : Tendsto (fun i=>(ENNReal.ofReal (κ i) • surfaceMeasure (M i)).real univ *
      reflectionMass (hM i) (t i) (u i).value (u i).smooth.continuous) atTop (𝓝 0)) :
    Tendsto (fun i=>∫ x,((physicalFilter (hM i) hn (ht i) p a b (u i)).value x-
      (u i).value x)^2 ∂(ENNReal.ofReal (κ i) • surfaceMeasure (M i))) atTop (𝓝 0) := by
  apply squeeze_zero (fun i=>integral_nonneg fun _=>sq_nonneg _)
    (fun i=>physicalFilter_scaled_error (hM i) hn (ht i) (hκ i) hab (u i))
  simpa only [mul_zero] using hRef.const_mul (((4:ℝ)^p-1)^2)

end YauGap.Frequency
