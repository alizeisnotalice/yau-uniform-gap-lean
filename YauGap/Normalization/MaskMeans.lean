module

public import YauGap.Normalization.MaskEnergy

/-! # Signed and absolute mask means, and smoothness of the absolute masks -/

@[expose] public noncomputable section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Set

namespace YauGap.Normalization

variable {X : Type*} [MeasurableSpace X]

/-- The squared sums of the signed and absolute means satisfy the same
finite-list Minkowski bound. -/
theorem mask_means_square_le (τ : Measure X) {u : X → ℝ} {v : X → ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (hi : Integrable (fun x => |u x|) τ) (ha : ∀ x, |v x| ≤ |u x|)
    {L : ℕ} (hL : 0 < L) (F : Finset ℤ) :
    (∑ j ∈ F, (∫ x, v x*logarithmicMask L j (u x) ∂τ)^2) ≤
      6*(L:ℝ)*(∫ x, |u x| ∂τ)^2 := by
  classical
  obtain ⟨D,hD,hχ⟩ := exists_amplitudeBump_deriv_bound
  let C := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : F => ℝ)).symm.toContinuousLinearMap
  let g : X → EuclideanSpace ℝ F := fun x => C (fun j => v x * logarithmicMask L j (u x))
  have hn (z : F → ℝ) : ‖C z‖^2 = ∑ j : F, (z j)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  have hpoint (x : X) : ‖g x‖ ≤ Real.sqrt (6*(L:ℝ)) * |u x| := by
    have hh : ‖g x‖^2 ≤ 6*(L:ℝ)*(u x)^2 := by
      rw [show g x = C _ from rfl,hn,Finset.sum_coe_sort F
        (fun j : ℤ => (v x * logarithmicMask L j (u x))^2)]
      simp only [mul_pow, ← Finset.mul_sum]
      have hV : (v x)^2 ≤ (u x)^2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ha x) 2
      calc
        _ ≤ (v x)^2*(6*(L:ℝ)) := mul_le_mul_of_nonneg_left
          (logarithmicMask_square_bounds hL F (u x) hD hχ).1 (sq_nonneg _)
        _ ≤ _ := (mul_le_mul_of_nonneg_right hV (by positivity)).trans_eq (mul_comm _ _)
    have hr : 0 ≤ Real.sqrt (6*(L:ℝ)) * |u x| := by positivity
    apply (sq_le_sq₀ (norm_nonneg _) hr).mp
    rwa [mul_pow, Real.sq_sqrt (by positivity),sq_abs]
  have hG : Measurable g :=
    C.continuous.measurable.comp (Measurable.of_eval (fun j : F =>
      hv.mul ((logarithmicMask_smooth hL j).continuous.measurable.comp hu)))
  have hGi : Integrable g τ :=
    (hi.const_mul (Real.sqrt (6*(L:ℝ)))).mono' hG.aestronglyMeasurable (ae_of_all _ hpoint)
  have hb := norm_integral_le_of_norm_le (hi.const_mul (Real.sqrt (6*(L:ℝ))))
    (ae_of_all _ hpoint)
  have hcoef (j : F) : (∫ x, g x ∂τ) j = ∫ x, v x*logarithmicMask L j (u x) ∂τ := by
    exact ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : F => ℝ) j).integral_comp_comm hGi).symm
  have hh := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [PiLp.norm_sq_eq_of_L2, integral_const_mul, mul_pow,Real.sq_sqrt (by positivity)] at hh
  simp only [Real.norm_eq_abs,sq_abs,hcoef] at hh
  rw [Finset.sum_coe_sort F (fun j : ℤ => (∫ x, v x*logarithmicMask L j (u x) ∂τ)^2)] at hh
  exact hh

theorem abs_mask_smooth {L : ℕ} (hL : 0 < L) (j : ℤ) :
    ContDiff ℝ ∞ (fun t : ℝ => |t| * logarithmicMask L j t) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · apply ((contDiffAt_id.neg).mul (logarithmicMask_smooth hL j).contDiffAt).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht] with y hy
    rw [abs_of_neg hy]
    rfl
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [logarithmicMask_eventually_zero hL j] with y hy
    rw [hy,mul_zero]
  · apply (contDiffAt_id.mul (logarithmicMask_smooth hL j).contDiffAt).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with y hy
    rw [abs_of_pos hy]
    rfl

/-- For the logarithmic cutoffs the absolute value is a smooth ambient
representative, and the pointwise gradient norm agrees with the signed one. -/
theorem surfaceGradient_abs_mask_norm_eq {n : ℕ} {M : Set (E (n+2))}
    {u : E (n+2) → ℝ} (hu : ContDiff ℝ ∞ u)
    {L : ℕ} (hL : 0 < L) (j : ℤ) (x : E (n+2)) :
    ‖surfaceGradient M (fun y => |u y| * logarithmicMask L j (u y)) x‖ =
      ‖surfaceGradient M (fun y => u y*logarithmicMask L j (u y)) x‖ := by
  let f := fun y => u y*logarithmicMask L j (u y)
  let g := fun y => |u y| * logarithmicMask L j (u y)
  have hf : ContDiff ℝ ∞ f := hu.mul ((logarithmicMask_smooth hL j).comp hu)
  have hg : ContDiff ℝ ∞ g := (abs_mask_smooth hL j).comp hu
  rcases lt_trichotomy (u x) 0 with hx | hx | hx
  · have he : g =ᶠ[𝓝 x] -f := by
      filter_upwards [hu.continuous.continuousAt.eventually_lt tendsto_const_nhds hx] with y hy
      change |u y| * _ = -(u y * _)
      rw [abs_of_neg hy,neg_mul]
    have hD := ((hf.differentiable (by simp) x).hasFDerivAt.neg.congr_of_eventuallyEq he).fderiv
    change ‖surfaceGradient M g x‖ = ‖surfaceGradient M f x‖
    unfold surfaceGradient gradient
    rw [hD,map_neg,map_neg,norm_neg]
  · have he := (logarithmicMask_eventually_zero hL j).comp_tendsto
      (show Tendsto u (𝓝 x) (𝓝 (0:ℝ)) by
        have ht : Tendsto u (𝓝 x) (𝓝 (u x)) := hu.continuous.continuousAt
        rwa [hx] at ht)
    have hf₀ : f =ᶠ[𝓝 x] (fun _ => 0) := he.mono (fun y hy => by
      change logarithmicMask L j (u y) = 0 at hy
      simp [f,hy])
    have hg₀ : g =ᶠ[𝓝 x] (fun _ => 0) := he.mono (fun y hy => by
      change logarithmicMask L j (u y) = 0 at hy
      simp [g,hy])
    change ‖surfaceGradient M g x‖ = ‖surfaceGradient M f x‖
    unfold surfaceGradient gradient
    rw [(hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq hf₀ |>.fderiv,
      (hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq hg₀ |>.fderiv]
  · have he : g =ᶠ[𝓝 x] f := by
      filter_upwards [tendsto_const_nhds.eventually_lt hu.continuous.continuousAt hx] with y hy
      change |u y| * _ = u y * _
      rw [abs_of_pos hy]
    have hD := ((hf.differentiable (by simp) x).hasFDerivAt.congr_of_eventuallyEq he).fderiv
    change ‖surfaceGradient M g x‖ = ‖surfaceGradient M f x‖
    unfold surfaceGradient gradient
    rw [hD]

end YauGap.Normalization
