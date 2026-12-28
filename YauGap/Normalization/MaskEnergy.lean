module

public import YauGap.Normalization.MaskTransition
public import YauGap.Green.WeakLimit
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Intrinsic localization of the Dirichlet energy -/

@[expose] public noncomputable section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory
open Filter Function MeasureTheory Set

namespace YauGap.Normalization

variable {n : ℕ} {M : Set (E (n+2))}

theorem maskSquareSum_smooth {L : ℕ} (hL : 0 < L) (F : Finset ℤ) :
    ContDiff ℝ ∞ (maskSquareSum L F) := by
  unfold maskSquareSum
  exact ContDiff.sum (fun j _ => (logarithmicMask_smooth hL j).pow 2)

theorem surfaceGradient_scalar_comp {f : E (n+2) → ℝ} {x : E (n+2)}
    {g : ℝ → ℝ} {a : ℝ} (hf : DifferentiableAt ℝ f x) (hg : HasDerivAt g a (f x)) :
    surfaceGradient M (g ∘ f) x = a • surfaceGradient M f x := by
  rw [surfaceGradient, gradient, (hg.comp_hasFDerivAt x hf.hasFDerivAt).fderiv]
  simp [surfaceGradient,gradient]

private theorem derivative_mask_identity {L : ℕ} (hL : 0 < L) (F : Finset ℤ) (t : ℝ) :
    (∑ j ∈ F, (deriv (fun v => v * logarithmicMask L j v) t)^2) =
      deriv (fun v => v * maskSquareSum L F v) t +
      ∑ j ∈ F, (t * deriv (logarithmicMask L j) t)^2 := by
  have hd (j : ℤ) := ((logarithmicMask_smooth hL j).differentiable (by simp) t).hasDerivAt
  have hA (j : ℤ) : deriv (fun v => v * logarithmicMask L j v) t =
      logarithmicMask L j t + t * deriv (logarithmicMask L j) t := by
    have hi := ((hasDerivAt_id' t).mul (hd j)).deriv
    change deriv (fun v => v * logarithmicMask L j v) t = _ at hi
    simpa only [one_mul] using hi
  have hS := HasDerivAt.fun_sum (u := F) (fun j _ => (hd j).pow 2)
  have hB := ((hasDerivAt_id' t).mul hS).deriv
  change deriv (fun v => v * maskSquareSum L F v) t = _ at hB
  rw [hB, one_mul]
  simp_rw [hA,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.pow_apply]
  ring

theorem surface_mask_energy_pointwise {f : E (n+2) → ℝ} (hf : ContDiff ℝ ∞ f)
    {L : ℕ} (hL : 0 < L) (F : Finset ℤ) (x : E (n+2)) :
    let m := fun j y => f y * logarithmicMask L j (f y)
    let S := fun y => f y * maskSquareSum L F (f y)
    (∑ j ∈ F, ‖surfaceGradient M (m j) x‖^2) =
      ⟪surfaceGradient M f x, surfaceGradient M S x⟫_ℝ +
      (∑ j ∈ F, (f x * deriv (logarithmicMask L j) (f x))^2)*‖surfaceGradient M f x‖^2 := by
  dsimp only
  have hf' := hf.differentiable (by simp) x
  have hA (j : ℤ) : Differentiable ℝ (fun v : ℝ => v * logarithmicMask L j v) :=
    (contDiff_id.mul (logarithmicMask_smooth hL j)).differentiable (by simp)
  have hS : Differentiable ℝ (fun v : ℝ => v * maskSquareSum L F v) :=
    (contDiff_id.mul (maskSquareSum_smooth hL F)).differentiable (by simp)
  rw [show (fun y => f y * maskSquareSum L F (f y)) =
      (fun v => v * maskSquareSum L F v) ∘ f from rfl,
    surfaceGradient_scalar_comp hf' (hS _).hasDerivAt,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  conv_lhs =>
    enter [2,j]
    change ‖surfaceGradient M ((fun v => v * logarithmicMask L j v) ∘ f) x‖^2
    rw [surfaceGradient_scalar_comp hf' (hA j _).hasDerivAt, norm_smul,
      Real.norm_eq_abs,mul_pow,sq_abs]
  rw [← Finset.sum_mul, derivative_mask_identity hL F, add_mul]

/-- The summed uncentered defect produced by the intrinsic logarithmic cutoffs
is bounded by the residual pairing and (O(1/L)) times the original energy. -/
theorem surface_mask_defect_le (hM : Hypersurface M) {f r : E (n+2) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hr : ContinuousOn r M) (ℓ : ℝ)
    (hLap : Green.IsLaplacian M f (fun x => -(r x + ℓ*f x)))
    {L : ℕ} (hL : 0 < L) (F : Finset ℤ) {D : ℝ} (hD : 0 ≤ D)
    (hχ : ∀ y, |deriv amplitudeBump y| ≤ D) :
    let m := fun j y => f y * logarithmicMask L j (f y)
    let S := fun y => f y * maskSquareSum L F (f y)
    (∑ j ∈ F, (dirichletEnergy M (m j) - ℓ*surfaceMass M (m j))) ≤
      (∫ x, S x*r x ∂surfaceMeasure M) +
        ((6*D^2/(Real.log 2)^2)/(L:ℝ))*dirichletEnergy M f := by
  let m := fun j y => f y * logarithmicMask L j (f y)
  let S := fun y => f y * maskSquareSum L F (f y)
  let C := (6*D^2/(Real.log 2)^2)/(L:ℝ)
  have hm (j : ℤ) : ContDiff ℝ ∞ (m j) := hf.mul ((logarithmicMask_smooth hL j).comp hf)
  have hS : ContDiff ℝ ∞ S := hf.mul ((maskSquareSum_smooth hL F).comp hf)
  have hMass : (∑ j ∈ F, surfaceMass M (m j)) = ∫ x, S x*f x ∂surfaceMeasure M := by
    simp only [surfaceMass]
    have hi (j : ℤ) : Integrable (fun x => (m j x)^2) (surfaceMeasure M) :=
      surface_integrable_of_continuousOn hM ((hm j).continuous.pow 2).continuousOn
    rw [← integral_finsetSum F (fun j _ => hi j)]
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp only [m,S,maskSquareSum]
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hE : (∑ j ∈ F, dirichletEnergy M (m j)) ≤
      dirichletForm M f S + C*dirichletEnergy M f := by
    simp only [dirichletEnergy,dirichletForm]
    rw [← integral_finsetSum F (fun j _ => integrable_surfaceGradient_sq hM
      ((hm j).of_le (by simp))), ← integral_const_mul]
    have hI := integrable_surfaceGradient_inner hM (hf.of_le (by simp)) (hS.of_le (by simp))
    have hfI := integrable_surfaceGradient_sq hM (hf.of_le (by simp))
    rw [← integral_add hI (hfI.const_mul C)]
    apply integral_mono (integrable_finsetSum _ fun j _ =>
      integrable_surfaceGradient_sq hM ((hm j).of_le (by simp))) (hI.add (hfI.const_mul C))
    intro x
    change (∑ j ∈ F, ‖surfaceGradient M (m j) x‖^2) ≤
      ⟪surfaceGradient M f x, surfaceGradient M S x⟫_ℝ + C*‖surfaceGradient M f x‖^2
    rw [surface_mask_energy_pointwise hf hL F]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (logarithmicMask_square_bounds hL F (f x) hD hχ).2 (sq_nonneg _)) _
  unfold dirichletForm at hE
  have hG := Green.green_first hM hf (hr.add (continuousOn_const.mul hf.continuous.continuousOn)).neg hLap hS
  have hR : Integrable (fun x => S x*r x) (surfaceMeasure M) :=
    surface_integrable_of_continuousOn hM (hS.continuous.continuousOn.mul hr)
  have hF : Integrable (fun x => S x*f x) (surfaceMeasure M) :=
    surface_integrable_of_continuousOn hM (hS.continuous.mul hf.continuous).continuousOn
  have hG' : dirichletForm M f S =
      (∫ x, S x*r x ∂surfaceMeasure M) + ℓ*(∫ x, S x*f x ∂surfaceMeasure M) := by
    rw [hG, ← integral_const_mul, ← integral_add hR (hF.const_mul ℓ), ← integral_neg]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [Pi.neg_apply,Pi.add_apply,Pi.mul_apply]
    ring
  change (∑ j ∈ F, (dirichletEnergy M (m j) - ℓ*surfaceMass M (m j))) ≤
    (∫ x, S x*r x ∂surfaceMeasure M) + C*dirichletEnergy M f
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hMass]
  exact (sub_le_sub_right hE _).trans_eq (by unfold dirichletForm at hG'; rw [hG']; ring)

end YauGap.Normalization
