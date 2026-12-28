module

public import YauGap.Regularity.Perturbation

/-! # Smooth dependence with varying, inhomogeneous boundary data -/

@[expose] public noncomputable section

namespace YauGap.Regularity

open Filter InnerProductSpace ContinuousLinearMap
open scoped ContDiff Topology

variable {P V H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem smooth_affine_family {x : P} {B : P → V →L[ℝ] V →L[ℝ] ℝ}
    (i : H →L[ℝ] V) (p u : P → V) (hp : ContDiffAt ℝ ∞ p x)
    (hB : ContDiffAt ℝ ∞ B x) (hc : IsCoercive (restrictedForm i (B x)))
    (ha : ∀ᶠ y in 𝓝 x, ∃ w, u y = p y + i w)
    (hweak : ∀ᶠ y in 𝓝 x, ∀ v, B y (u y) (i v) = 0) :
    ContDiffAt ℝ ∞ u x := by
  classical
  let A := fun y => restrictedForm i (B y)
  let b := fun y => -((B y (p y)).comp i)
  have hA : ContDiffAt ℝ ∞ A x :=
    ((contDiffAt_const (c := (compL ℝ H V ℝ).flip i)).clm_comp hB).clm_comp contDiffAt_const
  have hb : ContDiffAt ℝ ∞ b x :=
    ((hB.clm_apply hp).clm_comp contDiffAt_const).neg
  let w (y : P) := if h : ∃ z, u y = p y + i z then h.choose else 0
  have hw : ∀ᶠ y in 𝓝 x, u y = p y + i (w y) := by
    filter_upwards [ha] with y hy
    simp only [w, dite_eq_left hy]
    exact hy.choose_spec
  have he : ∀ᶠ y in 𝓝 x, ∀ v, A y (w y) v = b y v := by
    filter_upwards [hw, hweak] with y hy h v
    have h' := h v
    rw [hy, map_add, add_apply] at h'
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h')
  have hs := smooth_solution hA hb hc he
  exact (hp.add (i.contDiff.contDiffAt.comp x hs)).congr_of_eventuallyEq hw

end YauGap.Regularity
