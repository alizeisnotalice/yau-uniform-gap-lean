module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! # Smooth dependence for a coercive variational problem

The parameter enters only through a bounded bilinear form. At the base
parameter coercivity is required on the space of homogeneous variations. -/

@[expose] public noncomputable section

namespace YauGap.Regularity

open Filter InnerProductSpace ContinuousLinearMap
open scoped ContDiff Topology

variable {P V H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Lax–Milgram isomorphism with values in the continuous dual. -/
theorem invertible_of_coercive {B : H →L[ℝ] H →L[ℝ] ℝ}
    (hB : IsCoercive B) : B.IsInvertible := by
  let R : H ≃L[ℝ] (H →L[ℝ] ℝ) := (toDual ℝ H).toContinuousLinearEquiv
  refine ⟨hB.continuousLinearEquivOfBilin.trans R, ?_⟩
  ext v w
  exact hB.continuousLinearEquivOfBilin_apply v w

theorem smooth_solution {x : P} {A : P → H →L[ℝ] H →L[ℝ] ℝ}
    {b : P → H →L[ℝ] ℝ} {u : P → H}
    (hA : ContDiffAt ℝ ∞ A x) (hb : ContDiffAt ℝ ∞ b x) (hc : IsCoercive (A x))
    (hu : ∀ᶠ y in 𝓝 x, ∀ v, A y (u y) v = b y v) : ContDiffAt ℝ ∞ u x := by
  have hinv := invertible_of_coercive hc
  have hi : ContDiffAt ℝ ∞ (fun y => (A y).inverse) x :=
    hinv.contDiffAt_map_inverse.comp x hA
  refine (hi.clm_apply hb).congr_of_eventuallyEq ?_
  filter_upwards [hA.continuousAt.tendsto.eventually hinv.eventually_nhds, hu] with y hy h
  exact (hy.inverse_apply_eq.mpr (ContinuousLinearMap.ext fun v => (h v).symm)).symm

/-- Restriction of a form to a continuously included space of variations. -/
def restrictedForm (i : H →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] ℝ) :
    H →L[ℝ] H →L[ℝ] ℝ :=
  (((compL ℝ H V ℝ).flip i).comp B).comp i

omit [CompleteSpace H] in
@[simp] theorem restrictedForm_apply (i : H →L[ℝ] V) (B : V →L[ℝ] V →L[ℝ] ℝ)
    (u v : H) : restrictedForm i B u v = B (i u) (i v) := rfl


/-- A family with a fixed boundary value, tested against zero-boundary
variations, varies smoothly if the form does. The solution family itself
need not be known to be continuous in advance. -/
theorem smooth_affine_solution {x : P} {B : P → V →L[ℝ] V →L[ℝ] ℝ}
    (i : H →L[ℝ] V) (p : V) (u : P → V)
    (hB : ContDiffAt ℝ ∞ B x) (hc : IsCoercive (restrictedForm i (B x)))
    (ha : ∀ᶠ y in 𝓝 x, ∃ w, u y = p + i w)
    (hweak : ∀ᶠ y in 𝓝 x, ∀ v, B y (u y) (i v) = 0) :
    ContDiffAt ℝ ∞ u x := by
  classical
  let A := fun y => restrictedForm i (B y)
  let b := fun y => -((B y p).comp i)
  have hA : ContDiffAt ℝ ∞ A x :=
    ((contDiffAt_const (c := (compL ℝ H V ℝ).flip i)).clm_comp hB).clm_comp contDiffAt_const
  have hb : ContDiffAt ℝ ∞ b x :=
    ((hB.clm_apply contDiffAt_const).clm_comp contDiffAt_const).neg
  let w (y : P) := if h : ∃ z, u y = p + i z then h.choose else 0
  have hw : ∀ᶠ y in 𝓝 x, u y = p + i (w y) := by
    filter_upwards [ha] with y hy
    simp only [w, dite_eq_left hy]
    exact hy.choose_spec
  have he : ∀ᶠ y in 𝓝 x, ∀ v, A y (w y) v = b y v := by
    filter_upwards [hw, hweak] with y hy h v
    have h' := h v
    rw [hy, map_add, add_apply] at h'
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h')
  have hs := smooth_solution hA hb hc he
  exact (contDiffAt_const.add (i.contDiff.contDiffAt.comp x hs)).congr_of_eventuallyEq hw

end YauGap.Regularity
