module

public import YauGap.Spectral.NormalChainSpectralIntegral
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Topology

namespace YauGap.Spectral

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The squared weight on positive frequencies, transported to
Lebesgue measure on the entire logarithmic line. -/
theorem normal_chain_log_integral_of_lintegral (W : ℝ → ℝ) (hW : ∀ r, 0 ≤ W r)
    (hM : Measurable (fun t : ℝ => W (Real.exp t))) {J : ℝ} (hJ : 0 ≤ J)
    (hEq : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r⁻¹ * W r)) = ENNReal.ofReal J) :
    Integrable (fun t : ℝ => W (Real.exp t)) ∧ (∫ t, W (Real.exp t)) = J := by
  have hImage : Real.exp '' (univ : Set ℝ) = Ioi 0 := image_univ.trans Real.range_exp
  have hV := lintegral_image_eq_lintegral_abs_deriv_mul
    (f := Real.exp) (f' := Real.exp) MeasurableSet.univ
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn
    (fun r : ℝ => ENNReal.ofReal (r⁻¹ * W r))
  rw [hImage, Measure.restrict_univ] at hV
  have he (t : ℝ) : ENNReal.ofReal |Real.exp t| *
      ENNReal.ofReal ((Real.exp t)⁻¹ * W (Real.exp t)) = ENNReal.ofReal (W (Real.exp t)) := by
    rw [abs_of_pos (Real.exp_pos t), ← ENNReal.ofReal_mul (Real.exp_pos t).le,
      ← mul_assoc, mul_inv_cancel₀ (Real.exp_pos t).ne', one_mul]
  simp_rw [he] at hV
  have hLin : (∫⁻ t, ENNReal.ofReal (W (Real.exp t))) = ENNReal.ofReal J := hV.symm.trans hEq
  have hNon : 0 ≤ᵐ[(volume : Measure ℝ)] fun t : ℝ => W (Real.exp t) :=
    ae_of_all _ fun t => hW (Real.exp t)
  have hInt : Integrable (fun t : ℝ => W (Real.exp t)) :=
    (lintegral_ofReal_ne_top_iff_integrable hM.aestronglyMeasurable hNon).mp
      (hLin.trans_ne ENNReal.ofReal_ne_top)
  refine ⟨hInt, ?_⟩
  have hReal := congrArg ENNReal.toReal ((ofReal_integral_eq_lintegral_ofReal hInt hNon).trans hLin)
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun t => hW (Real.exp t)),
    ENNReal.toReal_ofReal hJ] using hReal

theorem normal_chain_filter_continuous_log (T : Normal.PositiveCompact H)
    (p : ℕ) (j : ℤ) (u : H) :
    Continuous (fun t : ℝ => normalChainResolventFilter T (Real.exp t)⁻¹ p j u) := by
  let s (t : ℝ) := (Real.exp t)⁻¹
  let P (t : ℝ) := T.P (s t)
  let R (t : ℝ) := T.R (s t)
  have hs : Continuous s := Real.continuous_exp.inv₀ (fun t => (Real.exp_pos t).ne')
  have hp (t : ℝ) : 0 < s t := inv_pos.mpr (Real.exp_pos t)
  have hP : Continuous P := continuous_iff_continuousAt.mpr fun t => by
    have h : ContinuousAt T.P (s t) := (T.smooth_P (hp t)).continuousAt
    exact h.comp (hs.continuousAt (x := t))
  have hR : Continuous R := continuous_iff_continuousAt.mpr fun t => by
    have h : ContinuousAt T.R (s t) := (T.smooth_R (hp t)).continuousAt
    exact h.comp (hs.continuousAt (x := t))
  have hIter (A : ℝ → H →L[ℝ] H) (hA : Continuous A) (w : ℝ → H) (hw : Continuous w)
      (k : ℕ) : Continuous (fun t => (A t : H → H)^[k] (w t)) := by
    induction k with
    | zero => exact hw
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact hA.clm_apply ih
  have h := hIter P hP _ (hIter R hR (fun _ => u) continuous_const ((p : ℤ)+j).toNat)
    ((p : ℤ)-j).toNat
  exact continuous_const.smul h

/-- The beta normalization used by the selected trace. -/
noncomputable def normalChainBetaMass (p : ℕ) : ℝ :=
  ∫ z in Ioi (0 : ℝ), (scalarFilter p z)^2 / z

/-- The ratio of the once-shifted mismatch energy to the beta mass. -/
noncomputable def normalChainBetaMismatch (p : ℕ) : ℝ :=
  (4 * (p : ℝ) + 2) / ((2 * (p : ℝ) - 1) * (2 * (p : ℝ) - 2))

theorem normal_chain_beta_mismatch_nonneg (p : ℕ) (hp : 2 ≤ p) :
    0 ≤ normalChainBetaMismatch p := by
  have hp' : 2 ≤ (p : ℝ) := by exact_mod_cast hp
  unfold normalChainBetaMismatch
  exact div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))

theorem normal_chain_filter_log_mass (T : Normal.PositiveCompact H)
    (u : H) (p : ℕ) (hp : 2 ≤ p) :
    let W (t : ℝ) := ‖normalChainResolventFilter T (Real.exp t)⁻¹ p 0 u‖^2
    Integrable W ∧ (∫ t, W t) = normalChainBetaMass p * ‖u‖^2 := by
  have h := normal_chain_spectral_integral_mass T u p hp
  rw [← ENNReal.ofReal_mul (scalarFilter_mass_pos p hp).le] at h
  exact normal_chain_log_integral_of_lintegral
    (fun r => ‖normalChainResolventFilter T r⁻¹ p 0 u‖^2) (fun _ => sq_nonneg _)
    ((normal_chain_filter_continuous_log T p 0 u).norm.pow (2 : ℕ)).measurable
    (mul_nonneg ((scalarFilter_mass_pos p hp).le) (sq_nonneg _)) h

theorem normal_chain_filter_log_mismatch (T : Normal.PositiveCompact H)
    (u : H) (p : ℕ) (hp : 2 ≤ p) :
    let W (t : ℝ) := ‖normalChainResolventFilter T (Real.exp t)⁻¹ p 1 u -
      normalChainResolventFilter T (Real.exp t)⁻¹ p 0 u‖^2
    Integrable W ∧ (∫ t, W t) = normalChainBetaMismatch p * normalChainBetaMass p * ‖u‖^2 := by
  have h := normal_chain_spectral_integral_mismatch T u p hp
  have hNon : 0 ≤ normalChainBetaMismatch p * normalChainBetaMass p :=
    mul_nonneg (normal_chain_beta_mismatch_nonneg p hp) (scalarFilter_mass_pos p hp).le
  have ha : ((p : ℤ)-1).toNat = p-1 := by omega
  have hb : ((p : ℤ)+1).toNat = p+1 := by omega
  have hW : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r⁻¹ *
      ‖normalChainResolventFilter T r⁻¹ p 1 u - normalChainResolventFilter T r⁻¹ p 0 u‖^2)) =
      ENNReal.ofReal (normalChainBetaMismatch p * normalChainBetaMass p * ‖u‖^2) := by
    rw [ENNReal.ofReal_mul hNon]
    simpa only [normalChainResolventFilter, sub_zero, add_zero, Int.toNat_natCast, ha, hb,
      normalChainBetaMismatch, normalChainBetaMass] using h
  have hm := (((normal_chain_filter_continuous_log T p 1 u).sub
    (normal_chain_filter_continuous_log T p 0 u)).norm.pow (2 : ℕ)).measurable
  exact normal_chain_log_integral_of_lintegral (fun r =>
    ‖normalChainResolventFilter T r⁻¹ p 1 u - normalChainResolventFilter T r⁻¹ p 0 u‖^2)
    (fun _ => sq_nonneg _) hm (mul_nonneg hNon (sq_nonneg _)) hW

end YauGap.Spectral
