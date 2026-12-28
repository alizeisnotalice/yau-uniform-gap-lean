module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set

namespace YauGap.Spectral

/-- The radial heat integral in the Bessel kernel with the dimensional
Gaussian and Gamma prefactors suppressed. -/
noncomputable def besselTraceHeatIntegral (a b : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ (-a - 1) * Real.exp (-t - b / t)

/-- The undamped heat integral is evaluated by real inversion, including
the absolute Jacobian and the full integration interval. -/
theorem bessel_trace_heat_majorant_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in Ioi (0 : ℝ), t ^ (-a - 1) * Real.exp (-(b / t))) =
      (1 / b)^a * Real.Gamma a := by
  let g (t : ℝ) := t ^ (a - 1) * Real.exp (-(b * t))
  have hSub := integral_comp_rpow_Ioi g (p := (-1 : ℝ)) (by norm_num)
  rw [show (∫ t in Ioi (0 : ℝ), g t) = (1 / b)^a * Real.Gamma a from
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb] at hSub
  refine (setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)).trans hSub
  have hp : t ^ (-a - 1) = t ^ ((-1 : ℝ) - 1) * (t ^ (-1 : ℝ))^(a - 1) := by
    rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    congr 1
    ring
  rw [hp]
  simp only [g, smul_eq_mul, abs_neg, abs_one, one_mul, ← mul_assoc, Real.rpow_neg_one,
    div_eq_mul_inv]

/-- Removing the exponential damping gives a finite upper bound for the
actual radial Bessel heat integral. -/
theorem bessel_trace_heat_integral_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ besselTraceHeatIntegral a b ∧
      besselTraceHeatIntegral a b ≤ (1 / b)^a * Real.Gamma a := by
  let J := Ioi (0 : ℝ)
  let F (t : ℝ) := t^(-a - 1) * Real.exp (-t - b / t)
  let G (t : ℝ) := t^(-a - 1) * Real.exp (-(b / t))
  have hG : IntegrableOn G J := by
    by_contra hNo
    have h := bessel_trace_heat_majorant_integral ha hb
    change (∫ t in J, G t) = _ at h
    rw [integral_undef hNo] at h
    exact (mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hb) _) (Real.Gamma_pos_of_pos ha)).ne' h.symm
  have hPt (t : ℝ) (ht : t ∈ J) : 0 ≤ F t ∧ F t ≤ G t := by
    exact ⟨mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _),
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [show 0 < t from ht]))
        (Real.rpow_nonneg ht.le _)⟩
  have hFm : Measurable F :=
    (measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp
      (measurable_id.neg.sub (measurable_const.div measurable_id)))
  have hF : IntegrableOn F J := by
    refine hG.mono' hFm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (hPt t ht).1]
    exact (hPt t ht).2
  have hAe : ∀ᵐ t ∂volume.restrict J, 0 ≤ F t ∧ F t ≤ G t :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono hPt
  refine ⟨integral_nonneg_of_ae (hAe.mono fun _ h => h.1), ?_⟩
  rw [← bessel_trace_heat_majorant_integral ha hb]
  exact integral_mono_ae hF hG (hAe.mono fun _ h => h.2)

/-- The heat representation gives the exact near-diagonal power for the
order-(2β) Bessel Gram kernel in bulk dimension (n+1). It also
gives a bounded tail when the separation is at least one. -/
theorem bessel_trace_heat_kernel_decay (n : ℕ) (hn : 0 < n)
    {β : ℝ} (hβ : β < 1) {r : ℝ} (hr : 0 < r) :
    let a := ((n : ℝ) + 1) / 2 - β
    0 ≤ besselTraceHeatIntegral a (r^2 / 4) ∧
      besselTraceHeatIntegral a (r^2 / 4) ≤
        (4 : ℝ)^a * Real.Gamma a * r^(2*β - ((n : ℝ) + 1)) := by
  let a := ((n : ℝ) + 1) / 2 - β
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := by dsimp [a]; linarith
  have hR : 0 < r^2 / 4 := div_pos (sq_pos_of_pos hr) (by norm_num)
  obtain ⟨h₀, hB⟩ := bessel_trace_heat_integral_le ha hR
  refine ⟨h₀, hB.trans_eq ?_⟩
  have hv : 1 / (r^2 / 4) = 4 / r^2 := by field_simp [hr.ne']
  have hp : (r^2)^a = r^(2*a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num
  have he : -(2 * a) = 2*β - ((n : ℝ) + 1) := by dsimp [a]; ring
  rw [hv, Real.div_rpow (by norm_num) (sq_nonneg r), hp, div_eq_mul_inv,
    ← Real.rpow_neg hr.le, he]
  ring

end YauGap.Spectral
