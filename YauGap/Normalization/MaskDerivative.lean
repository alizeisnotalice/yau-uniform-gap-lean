module

public import YauGap.Normalization.Mask
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Derivative and difference bounds for the finite lists of logarithmic masks -/

@[expose] public noncomputable section

open scoped BigOperators ContDiff Topology
open Filter Function Set Metric

namespace YauGap.Normalization

theorem mul_deriv_logarithmicMask {L : ℕ} (hL : 0 < L) (j : ℤ)
    {x : ℝ} (hx : x ≠ 0) :
    x * deriv (logarithmicMask L j) x =
      deriv (logProfile L j) (Real.log x / Real.log 2) / Real.log 2 := by
  have h := (((logProfile_smooth L j).differentiable (by simp) _).hasDerivAt.comp x
    ((Real.hasDerivAt_log hx).div_const (Real.log 2)))
  have he : logarithmicMask L j =ᶠ[𝓝 x] (fun y => logProfile L j (Real.log y / Real.log 2)) := by
    filter_upwards [isOpen_compl_singleton.eventually_mem
      (show x ∉ ({0}:Set ℝ) by simpa using hx)] with y hy
    simp [logarithmicMask, show y ≠ 0 by simpa using hy]
  rw [(h.congr_of_eventuallyEq he).deriv]
  field_simp

theorem logarithmicMask_square_bounds {L : ℕ} (hL : 0 < L) (F : Finset ℤ) (x : ℝ)
    {D : ℝ} (hD : 0 ≤ D) (hχ : ∀ y, |deriv amplitudeBump y| ≤ D) :
    (∑ j ∈ F, (logarithmicMask L j x)^2) ≤ 6*(L:ℝ) ∧
      (∑ j ∈ F, (x * deriv (logarithmicMask L j) x)^2) ≤
        (6*D^2/(Real.log 2)^2)/(L:ℝ) := by
  by_cases hx : x = 0
  · simp [hx, logarithmicMask]
    positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hv,hd⟩ := logProfile_square_bounds hL F (Real.log x / Real.log 2) hD hχ
  refine ⟨by simpa [logarithmicMask, hx] using hv, ?_⟩
  simp only [mul_deriv_logarithmicMask hL _ hx, div_pow]
  rw [← Finset.sum_div]
  exact (div_le_div_of_nonneg_right hd (sq_nonneg (Real.log 2))).trans_eq (by ring)

/-- The list is Lipschitz in its logarithmic variable, with squared Lipschitz
constant of order (1/L), uniformly in the truncation. -/
theorem logProfile_difference_square_bound {L : ℕ} (hL : 0 < L)
    (F : Finset ℤ) (a b : ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hχ : ∀ y, |deriv amplitudeBump y| ≤ D) :
    (∑ j ∈ F, (logProfile L j a - logProfile L j b)^2) ≤
      (6*D^2/(L:ℝ)) * (a-b)^2 := by
  classical
  let A := 6*D^2/(L:ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let C := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : F => ℝ)).symm.toContinuousLinearMap
  let g : ℝ → EuclideanSpace ℝ F := fun x => C (fun j => logProfile L j x)
  have hd (x : ℝ) : HasDerivAt g (C (fun j => deriv (logProfile L j) x)) x := by
    have hp : HasDerivAt (fun y => fun j : F => logProfile L j y)
        (fun j : F => deriv (logProfile L j) x) x :=
      hasDerivAt_pi.mpr (fun j => ((logProfile_smooth L j).differentiable (by simp) x).hasDerivAt)
    exact C.hasFDerivAt.comp_hasDerivAt x hp
  have hconv (v : F → ℝ) : ‖C v‖^2 = ∑ j : F, (v j)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  have hnorm (x : ℝ) : ‖deriv g x‖ ≤ Real.sqrt A := by
    rw [← Real.sqrt_sq (norm_nonneg (deriv g x))]
    apply Real.sqrt_le_sqrt
    rw [(hd x).deriv, hconv, Finset.sum_coe_sort F (fun j : ℤ =>
      (deriv (logProfile L j) x)^2)]
    exact (logProfile_square_bounds hL F x hD hχ).2
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
    (fun x _ => (hd x).differentiableAt) (fun x _ => hnorm x)
      (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ b) (mem_univ a)
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  change ‖C _ - C _‖^2 ≤ (Real.sqrt A * ‖a-b‖)^2 at hh
  rw [← map_sub, hconv, mul_pow, Real.sq_sqrt hA, Real.norm_eq_abs, sq_abs] at hh
  simp only [Pi.sub_apply] at hh
  rw [Finset.sum_coe_sort F (fun j : ℤ => (logProfile L j a - logProfile L j b)^2)] at hh
  exact hh

private theorem log_difference_sq_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a*b*(Real.log a - Real.log b)^2 ≤ (a-b)^2 := by
  wlog h : b ≤ a generalizing a b
  · have hz := this hb ha (le_of_not_ge h)
    simpa only [mul_comm b a, ← neg_sub (Real.log a) (Real.log b), neg_sq,
      ← neg_sub a b] using hz
  let r := Real.sqrt a / Real.sqrt b
  have ha₁ := Real.sqrt_pos.mpr ha
  have hb₁ := Real.sqrt_pos.mpr hb
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hr : 1 ≤ r := (le_div_iff₀ hb₁).mpr (by simpa using Real.sqrt_le_sqrt h)
  have hlog := Real.self_le_sinh_iff.mpr (Real.log_nonneg hr)
  rw [Real.sinh_log hrpos] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ 2*Real.sqrt a*Real.sqrt b by positivity)
  have hleft : Real.log r = (Real.log a - Real.log b)/2 := by
    rw [show r = Real.sqrt a / Real.sqrt b from rfl, Real.log_div ha₁.ne' hb₁.ne',
      Real.log_sqrt ha.le, Real.log_sqrt hb.le]
    ring
  have hright : (2*Real.sqrt a*Real.sqrt b)*((r-r⁻¹)/2) = a-b := by
    dsimp only [r]
    rw [inv_div]
    field_simp [ha₁.ne',hb₁.ne']
    nlinarith [Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]
  rw [hleft, hright] at hmul
  have hpos : 0 ≤ Real.log a - Real.log b := sub_nonneg.mpr (Real.log_le_log hb h)
  have hh : (Real.sqrt a*Real.sqrt b)*(Real.log a - Real.log b) ≤ a-b := by
    nlinarith only [hmul]
  have hh₂ := pow_le_pow_left₀ (by positivity : 0 ≤
    (Real.sqrt a*Real.sqrt b)*(Real.log a - Real.log b)) hh 2
  rwa [mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le] at hh₂

/-- Pairwise weighted error in the manuscript's normal localization estimate. -/
theorem logarithmicMask_weighted_difference_bound {L : ℕ} (hL : 0 < L)
    (F : Finset ℤ) (v w : ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hχ : ∀ y, |deriv amplitudeBump y| ≤ D) :
    |v*w| * (∑ j ∈ F, (logarithmicMask L j v - logarithmicMask L j w)^2) ≤
      ((6*D^2/(Real.log 2)^2)/(L:ℝ)) * (v-w)^2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 ≤ (6*D^2/(Real.log 2)^2)/(L:ℝ) := by positivity
  by_cases hv : v = 0
  · simp [hv, mul_nonneg hK (sq_nonneg w)]
  by_cases hw : w = 0
  · simp [hw, mul_nonneg hK (sq_nonneg v)]
  have hb := logProfile_difference_square_bound hL F (Real.log v / Real.log 2)
    (Real.log w / Real.log 2) hD hχ
  simp only [logarithmicMask, if_neg hv, if_neg hw]
  refine (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans ?_
  rw [← sub_div, div_pow, abs_mul]
  have he := log_difference_sq_le (abs_pos.mpr hv) (abs_pos.mpr hw)
  rw [Real.log_abs, Real.log_abs] at he
  calc
    |v| * |w| * (6 * D ^ 2 / ↑L * ((Real.log v - Real.log w) ^ 2 / Real.log 2 ^ 2)) =
        ((6*D^2/(Real.log 2)^2)/(L:ℝ)) *
          (|v| * |w| * (Real.log v - Real.log w)^2) := by ring
    _ ≤ ((6*D^2/(Real.log 2)^2)/(L:ℝ)) * (|v| - |w|)^2 :=
      mul_le_mul_of_nonneg_left he hK
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hK
      rw [← sq_abs (|v| - |w|), ← sq_abs (v-w)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) 2

end YauGap.Normalization
