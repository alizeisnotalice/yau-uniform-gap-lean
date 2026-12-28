module

public import YauGap.Normal.Resolvent
public import YauGap.Spectral.LogIntegral

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace YauGap.Spectral

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The true shifted inverse satisfies the resolvent difference identity
on every pair of positive parameters. -/
theorem normal_chain_flux_sub (T : Normal.PositiveCompact H) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (u : H) :
    T.flux t u - T.flux s u = (s-t) • T.flux t (T.flux s u) := by
  let x := T.flux s u
  have h₁ : u = T.op x + s • x := (T.flux_iff hs u x).1 rfl
  have h₂ : T.flux t (T.op x + t • x) = x := (T.flux_iff ht _ _).2 rfl
  have hSub : u - (T.op x + t • x) = (s-t) • x := by rw [h₁, sub_smul]; abel
  calc
    _ = T.flux t (u - (T.op x + t • x)) := by rw [map_sub, h₂]
    _ = _ := by rw [hSub, map_smul]

/-- The norm derivative of the actual shifted inverse, applied to an
arbitrary Hilbert vector. The proof uses the resolvent identity and
the existing operator-norm continuity of the inverse. -/
theorem normal_chain_hasDerivAt_flux (T : Normal.PositiveCompact H) {s : ℝ}
    (hs : 0 < s) (u : H) :
    HasDerivAt (fun t => T.flux t u) (-(T.flux s (T.flux s u))) s := by
  let F (t : ℝ) := T.flux t (T.flux s u)
  have hD : DifferentiableAt ℝ F s :=
    ((T.smooth_flux hs).differentiableAt (by simp)).clm_apply (differentiableAt_const (T.flux s u))
  have hScalar : HasDerivAt (fun t : ℝ => s-t) (-1) s := by
    simpa only [id_eq] using (hasDerivAt_id s).const_sub s
  have hProduct := hScalar.smul hD.hasDerivAt
  rw [sub_self, zero_smul, zero_add, neg_smul, one_smul] at hProduct
  have hPath := hProduct.const_add (T.flux s u)
  refine hPath.congr_of_eventuallyEq ?_
  have hN : ∀ᶠ t in 𝓝 s, 0 < t := Ioi_mem_nhds hs
  filter_upwards [hN] with t ht
  change T.flux t u = T.flux s u + (s-t) • F t
  simpa only [add_comm] using (sub_eq_iff_eq_add.mp (normal_chain_flux_sub T hs ht u))

private theorem normal_chain_flux_op_commute (T : Normal.PositiveCompact H) {s : ℝ}
    (hs : 0 < s) (u : H) : T.flux s (T.op (T.flux s u)) = T.op (T.flux s (T.flux s u)) := by
  let x := T.flux s u
  have h₁ : T.op x = u-s • x := eq_sub_of_add_eq ((T.flux_iff hs u x).1 rfl).symm
  have h₂ : T.op (T.flux s x) = x-s • T.flux s x :=
    eq_sub_of_add_eq ((T.flux_iff hs x _).1 rfl).symm
  change T.flux s (T.op x) = _
  rw [h₁, map_sub, map_smul, h₂]

/-- For (s = exp(-t)), the actual resolvent vector derivative is (RP)
at each logarithmic scale. -/
theorem normal_chain_hasDerivAt_log_resolvent (T : Normal.PositiveCompact H) (t : ℝ) (u : H) :
    HasDerivAt (fun v => T.P (Real.exp (-v)) u)
      (T.R (Real.exp (-t)) (T.P (Real.exp (-t)) u)) t := by
  let s := Real.exp (-t)
  have hs : 0 < s := Real.exp_pos _
  have he : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-s) t := by
    have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    change HasDerivAt (fun v : ℝ => Real.exp (-v)) (Real.exp (-t) * (-1)) t at h
    simpa only [s, mul_neg, mul_one] using h
  have hFlux := (normal_chain_hasDerivAt_flux T hs u).scomp_of_eq t he rfl
  have hP := T.op.hasFDerivAt.comp_hasDerivAt t hFlux
  change HasDerivAt (fun v => T.P (Real.exp (-v)) u)
    (T.op ((-s) • (-(T.flux s (T.flux s u))))) t at hP
  rw [neg_smul_neg, map_smul] at hP
  change HasDerivAt (fun v => T.P (Real.exp (-v)) u)
    (s • T.flux s (T.op (T.flux s u))) t
  rw [normal_chain_flux_op_commute T hs]
  exact hP

/-- On a Hilbert form domain with continuous defect, the genuine compact
normal resolvent has the manuscript's integrated mixed-defect bound. -/
theorem normal_chain_actual_resolvent_log_defect (T : Normal.PositiveCompact H)
    (B : H →L[ℝ] H →L[ℝ] ℝ) (hSym : ∀ u v, B u v = B v u) (hPos : ∀ u, 0 ≤ B u u)
    (hCross : ∀ s > 0, ∀ u, 0 ≤ B (T.P s u) (T.R s u)) (u : H) :
    let w (t : ℝ) := T.R (Real.exp (-t)) (T.P (Real.exp (-t)) u)
    MeasureTheory.Integrable (fun t => B (w t) (w t)) ∧
      (∫ t, B (w t) (w t)) ≤ B u u / 2 := by
  let P (t : ℝ) := T.P (Real.exp (-t))
  let R (t : ℝ) := T.R (Real.exp (-t))
  let e (t : ℝ) := Real.exp (-t)
  have he : Continuous e := Real.continuous_exp.comp continuous_neg
  have hP : Continuous P := continuous_iff_continuousAt.mpr fun t => by
    have h : ContinuousAt T.P (e t) := (T.smooth_P (Real.exp_pos (-t))).continuousAt
    exact h.comp (he.continuousAt (x := t))
  have hR : Continuous R := continuous_iff_continuousAt.mpr fun t => by
    have h : ContinuousAt T.R (e t) := (T.smooth_R (Real.exp_pos (-t))).continuousAt
    exact h.comp (he.continuousAt (x := t))
  exact integrated_mixed_resolvent_defect B hSym hPos P R
    (fun t => T.split (Real.exp_pos (-t))) (fun t => hCross _ (Real.exp_pos (-t))) u
    (fun t => normal_chain_hasDerivAt_log_resolvent T t u)
    (hR.clm_apply (hP.clm_apply continuous_const))

end YauGap.Spectral
