module

public import YauGap.Seeley.HalfSpace
public import YauGap.Seeley.Moments
public import Mathlib.Analysis.Calculus.SmoothSeries

/-! # Uniformly convergent reflections on the opposite closed half-space -/

@[expose] public noncomputable section

open Filter Set Function
open scoped ContDiff Topology

namespace YauGap.Seeley

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E (n+1) → F} {i : Fin (n+1)} {b : Bool} {x : E (n+1)}

theorem support_deriv (hc : HasCompactSupport f) (S : Set (E (n+1))) :
    HasCompactSupport (fderivWithin ℝ f S) := by
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro y hy
  by_contra h
  have he := notMem_tsupport_iff_eventuallyEq.mp h
  have hz : fderivWithin ℝ f S y = 0 := by
    rw [(he.filter_mono nhdsWithin_le_nhds).fderivWithin_eq he.eq_of_nhds,
      fderivWithin_zero, Pi.zero_apply]
  exact hy hz

omit [NormedSpace ℝ F] in
theorem exists_bound (hf : ContinuousOn f (side i b)) (hc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ side i b, ‖f y‖ ≤ C := by
  obtain ⟨K,hK⟩ := (hc.inter_right (side_closed i b)).exists_bound_of_continuousOn
    (hf.mono inter_subset_right)
  refine ⟨max K 0, le_max_right _ _, fun y hy => ?_⟩
  by_cases hs : y ∈ tsupport f
  · exact (hK y ⟨hs,hy⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hs, norm_zero]
    exact le_max_right _ _

def reflected (i : Fin (n+1)) (m : ℕ) (f : E (n+1) → F) (x : E (n+1)) : F :=
  ∑' j : Index, coeff m j • f (reflect i (scale j) x)

open Classical

def extend (i : Fin (n+1)) (b : Bool) (m : ℕ) (f : E (n+1) → F) : E (n+1) → F :=
  (side i b).piecewise f (reflected i m f)

theorem extend_eq (m : ℕ) (f : E (n+1) → F) :
    EqOn (extend i b m f) f (side i b) := by
  intro x hx
  exact piecewise_eq_of_mem _ _ _ hx

theorem extend_eq_reflected (m : ℕ) (f : E (n+1) → F) :
    EqOn (extend i b m f) (reflected i m f) (side i (!b)) := by
  intro x hx
  by_cases hy : x ∈ side i b
  · rw [extend_eq m f hy, reflected]
    simp only [reflect_fixed i _ (side_inter i b hy hx)]
    have hs := (coeff_hasSum m).smul_const (f x)
    rw [one_smul] at hs
    exact hs.tsum_eq.symm
  · exact piecewise_eq_of_notMem _ _ _ hy

variable [CompleteSpace F]

theorem reflected_summable (m : ℕ) (hf : ContinuousOn f (side i b))
    (hc : HasCompactSupport f) (hx : x ∈ side i (!b)) :
    Summable (fun j : Index => coeff m j • f (reflect i (scale j) x)) := by
  obtain ⟨C,_,hC⟩ := exists_bound hf hc
  apply Summable.of_norm_bounded ((coeff_summable m).norm.mul_right C)
  intro j
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC _ (reflect_maps i b (scale_neg j) hx)) (norm_nonneg _)

theorem continuous_reflected (m : ℕ) (hf : ContinuousOn f (side i b))
    (hc : HasCompactSupport f) : ContinuousOn (reflected i m f) (side i (!b)) := by
  obtain ⟨C,_,hC⟩ := exists_bound hf hc
  refine continuousOn_tsum (fun j => continuousOn_const.smul
    (hf.comp (reflect i (scale j)).continuous.continuousOn (reflect_maps i b (scale_neg j))))
    ((coeff_summable m).norm.mul_right C) ?_
  intro j y hy
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC _ (reflect_maps i b (scale_neg j) hy)) (norm_nonneg _)

theorem continuous_extend (m : ℕ) (hf : ContinuousOn f (side i b))
    (hc : HasCompactSupport f) : Continuous (extend i b m f) := by
  have h := (hf.congr (extend_eq m f)).union_of_isClosed
    ((continuous_reflected m hf hc).congr (extend_eq_reflected m f)) (side_closed i b)
      (side_closed i (!b))
  rw [side_union, continuousOn_univ] at h
  exact h

end YauGap.Seeley
