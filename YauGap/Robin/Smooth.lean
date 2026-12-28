module

public import YauGap.Robin.Gain

/-! # Smoothness of the resolvent and flux on centered smooth boundary functions -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace YauGap.Normal

open Resolvent Harmonic Limit

variable {n : ℕ} {M : Set (E (n+2))} {s : ℝ} {a : E (n+2) → ℝ}

theorem smooth_P_of_smooth (hM : Hypersurface M) (hn : 0 < n) (hs : 0 < s)
    (ha : ContDiff ℝ ∞ a) (x : centered hM) (hx : surfaceL2 hM a ha.continuous = x.val) :
    ∃ f : E (n+2) → ℝ, ∃ hf : ContDiff ℝ ∞ f,
      surfaceL2 hM f hf.continuous = ((inverseNormal hM).P s x).val := by
  obtain ⟨b,hb,he⟩ := robin_condition hM hs ha x hx.symm
  let q := (inverseNormal hM).flux s x
  obtain ⟨w⟩ := Robin.data_of_robin hM q hb he
  obtain ⟨g,hg,hgu⟩ := w.smooth_trace hn hb hs
  obtain ⟨c,hc⟩ := ((pair_iff_potential hM _ _).mp (N_resolvent hM s x)).2
  refine ⟨fun y => g y - c,hg.sub contDiff_const,?_⟩
  rw [surfaceL2_sub hM hg.continuous
    (show Continuous (fun _ : E (n+2) => c) from continuous_const), const_surfaceL2, hgu]
  exact sub_eq_of_eq_add hc

theorem smooth_R_of_smooth (hM : Hypersurface M) (hn : 0 < n) (hs : 0 < s)
    (ha : ContDiff ℝ ∞ a) (x : centered hM) (hx : surfaceL2 hM a ha.continuous = x.val) :
    ∃ f : E (n+2) → ℝ, ∃ hf : ContDiff ℝ ∞ f,
      surfaceL2 hM f hf.continuous = ((inverseNormal hM).R s x).val := by
  obtain ⟨f,hf,hf'⟩ := smooth_P_of_smooth hM hn hs ha x hx
  refine ⟨fun y => a y - f y,ha.sub hf,?_⟩
  rw [surfaceL2_sub hM ha.continuous hf.continuous, hx, hf']
  exact congrArg Subtype.val (sub_eq_iff_eq_add.mpr
    (((inverseNormal hM).split hs x).symm.trans (add_comm _ _)))

end YauGap.Normal
