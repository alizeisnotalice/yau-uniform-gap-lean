module

public import YauGap.Normal.Resolvent

/-! # Two-scale resolvent identity in the ambient Hilbert space -/

@[expose] public noncomputable section

namespace YauGap.Normal.PositiveCompact

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : PositiveCompact H) {s t : ℝ}

theorem shifted_P (hs : 0 < s) (x : H) : T.shifted s (T.P s x) = T.op x := by
  have h := congrArg T.op (T.split hs x)
  rw [map_add] at h
  rw [shifted_apply, ← h]
  exact congrArg (T.op (T.P s x) + ·) (map_smul T.op s (T.flux s x)).symm

theorem shifted_injective (hs : 0 < s) : Function.Injective (T.shifted s) := by
  intro x y h
  have he (z) : T.flux s (T.shifted s z) = z := (T.flux_iff hs _ _).mpr rfl
  exact (he x).symm.trans ((congrArg (T.flux s) h).trans (he y))

theorem difference (hs : 0 < s) (ht : 0 < t) (x : H) :
    T.P t x - T.P s x = (s / t - 1) • T.R t (T.P s x) := by
  have hr (u : H) : T.shifted t (T.R t u) = t • u := by
    change T.shifted t (t • T.flux t u) = _
    rw [map_smul, shifted_apply]
    exact congrArg (t • ·) (T.split ht u)
  apply T.shifted_injective ht
  rw [map_sub, T.shifted_P ht, map_smul, hr, smul_smul, sub_mul, div_mul_cancel₀ _ ht.ne',
    one_mul, ← T.shifted_P hs, shifted_apply, shifted_apply, sub_smul]
  abel

end YauGap.Normal.PositiveCompact
