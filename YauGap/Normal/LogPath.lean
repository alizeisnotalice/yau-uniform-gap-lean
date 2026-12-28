module

public import YauGap.Normal.Filter
public import YauGap.Normal.Difference
public import YauGap.Spectral.LogIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Differentiation with respect to log frequency in the surface graph norm -/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace YauGap.Normal

variable {n : ℕ} {M : Set (E (n+2))} (hM : Hypersurface M) (hn : 0 < n)

def logP (t : ℝ) := P hM hn (Real.exp (-t))
def logR (t : ℝ) := R hM hn (Real.exp (-t))

theorem log_difference (x : testSpace hM) (a t : ℝ) :
    logP hM hn t x - logP hM hn a x =
      (Real.exp (t-a) - 1) • logR hM hn t (logP hM hn a x) := by
  apply embed_injective hM
  unfold logP logR
  rw [map_sub, map_smul, embed_P hM hn (Real.exp_pos _), embed_P hM hn (Real.exp_pos _),
    embed_R hM hn (Real.exp_pos _), embed_P hM hn (Real.exp_pos _),
    (inverseNormal hM).difference (Real.exp_pos _) (Real.exp_pos _),
    ← Real.exp_sub, show -a - -t = t - a by ring]

theorem continuous_logP (x : testSpace hM) :
    Continuous (fun t => logP hM hn t x) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hc : Continuous (fun t => ‖Real.exp (t-a) - 1‖ * ‖logP hM hn a x‖) :=
    ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).sub
      continuous_const).norm.mul continuous_const
  have hlim := hc.tendsto a
  simp only [sub_self,Real.exp_zero,norm_zero,zero_mul] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => dist_nonneg)
  intro t
  dsimp only
  rw [dist_eq_norm,log_difference, norm_smul]
  exact mul_le_mul_of_nonneg_left
    (H1_contract hM hn (Real.exp_pos (-t)) (logP hM hn a x)).2 (norm_nonneg _)

theorem continuous_logR (x : testSpace hM) :
    Continuous (fun t => logR hM hn t x) :=
  continuous_const.sub (continuous_logP hM hn x)

theorem hasDerivAt_logP (x : testSpace hM) (a : ℝ) :
    HasDerivAt (fun t => logP hM hn t x) (logR hM hn a (logP hM hn a x)) a := by
  let e (t : ℝ) := Real.exp (t-a)
  have he : HasDerivAt e 1 a := by
    simpa only [id_eq, sub_self, Real.exp_zero, mul_one, one_mul] using
      ((hasDerivAt_id a).sub_const a).exp
  have h₁ := he.tendsto_slope
  have h₂ := (continuous_logR hM hn (logP hM hn a x)).continuousWithinAt
    (x := a) (s := {a}ᶜ)
  have h₃ := h₁.smul (show Tendsto _ _ _ from h₂)
  rw [one_smul] at h₃
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine h₃.congr fun t => ?_
  simp only [slope, vsub_eq_sub, log_difference, e, sub_self, Real.exp_zero, smul_smul,
    smul_eq_mul]

theorem continuous_logR_path {f : ℝ → testSpace hM} (hf : Continuous f) :
    Continuous (fun t => logR hM hn t (f t)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  have h₀ : Tendsto (fun t => logR hM hn t (f t - f a)) (𝓝 a) (𝓝 0) := by
    apply squeeze_zero_norm _ ((tendsto_iff_norm_sub_tendsto_zero.mp (hf.tendsto a)))
    exact fun t => (H1_contract hM hn (Real.exp_pos (-t)) (f t - f a)).2
  have h := h₀.add ((continuous_logR hM hn (f a)).tendsto a)
  rw [zero_add] at h
  exact h.congr fun t => by rw [map_sub, sub_add_cancel]

end YauGap.Normal
