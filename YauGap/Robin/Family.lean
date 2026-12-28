module

public import YauGap.Regularity.Perturbation

/-! # Smooth dependence with a varying load and fixed affine space -/

@[expose] public noncomputable section

namespace YauGap.Robin

open Regularity
open Filter InnerProductSpace ContinuousLinearMap
open scoped ContDiff Topology

variable {P V H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem smooth_forcing {x : P} {B : P → V →L[ℝ] V →L[ℝ] ℝ}
    {L : P → V →L[ℝ] ℝ} (i : H →L[ℝ] V) (p : V) (u : P → V)
    (hB : ContDiffAt ℝ ∞ B x) (hL : ContDiffAt ℝ ∞ L x) (hc : IsCoercive (restrictedForm i (B x)))
    (ha : ∀ᶠ y in 𝓝 x, ∃ w, u y = p + i w)
    (hweak : ∀ᶠ y in 𝓝 x, ∀ v, B y (u y) (i v) = L y (i v)) :
    ContDiffAt ℝ ∞ u x := by
  classical
  let A := fun y => restrictedForm i (B y)
  let b := fun y => (L y - B y p).comp i
  have hA : ContDiffAt ℝ ∞ A x :=
    ((contDiffAt_const (c := (compL ℝ H V ℝ).flip i)).clm_comp hB).clm_comp contDiffAt_const
  have hb : ContDiffAt ℝ ∞ b x :=
    (hL.sub (hB.clm_apply contDiffAt_const)).clm_comp contDiffAt_const
  let w (y : P) := if h : ∃ z, u y = p + i z then h.choose else 0
  have hw : ∀ᶠ y in 𝓝 x, u y = p + i (w y) := by
    filter_upwards [ha] with y hy
    simp only [w, dite_eq_left hy]
    exact hy.choose_spec
  have he : ∀ᶠ y in 𝓝 x, ∀ v, A y (w y) v = b y v := by
    filter_upwards [hw, hweak] with y hy h v
    have h' := h v
    rw [hy, map_add, add_apply] at h'
    exact eq_sub_of_add_eq ((add_comm _ _).trans h')
  have hs := smooth_solution hA hb hc he
  exact (contDiffAt_const.add (i.contDiff.contDiffAt.comp x hs)).congr_of_eventuallyEq hw

end YauGap.Robin
