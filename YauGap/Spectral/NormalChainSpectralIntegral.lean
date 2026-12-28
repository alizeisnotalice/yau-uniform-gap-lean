module

public import YauGap.Spectral.NormalChainSpectralCoefficients
public import YauGap.Spectral.LogIntegral

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace YauGap.Spectral

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The nonnegative integral version of logarithmic inversion, including
ordinary integrability when the unshifted scalar integral is positive. -/
theorem normal_chain_scalar_frequency_lintegral {ν : ℝ} (hν : 0 < ν) (K : ℝ → ℝ)
    (hK : ∀ z > 0, 0 ≤ K z) (hJ : 0 < ∫ z in Ioi (0 : ℝ), z⁻¹ * K z) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r⁻¹ * K (ν/r))) =
      ENNReal.ofReal (∫ z in Ioi (0 : ℝ), z⁻¹ * K z) := by
  have hEq := positive_frequency_integral hν K
  have hI : IntegrableOn (fun r : ℝ => r⁻¹ * K (ν/r)) (Ioi 0) := by
    by_contra hNo
    rw [integral_undef hNo] at hEq
    exact hJ.ne' hEq.symm
  have hPos : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioi 0)] fun r : ℝ => r⁻¹ * K (ν/r) :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun r hr =>
      mul_nonneg (inv_nonneg.mpr hr.le) (hK _ (div_pos hν hr))
  rw [← ofReal_integral_eq_lintegral_ofReal hI hPos, hEq]

/-- The countable spectral Parseval sum passes through the actual
positive logarithmic integral. Each spectral frequency has its own
change of variables, without any uniform lower frequency bound. -/
theorem normal_chain_spectral_parseval_integral (T : Normal.PositiveCompact H)
    (u : H) (v : ℝ → H)
    (K : ℝ → ℝ) (hKm : Measurable K) (hK : ∀ z > 0, 0 ≤ K z)
    (hJ : 0 < ∫ z in Ioi (0 : ℝ), z⁻¹ * K z)
    (hCoeff : ∀ r > 0, ∀ i : T.SpectralIndex,
      ‖⟪T.spectralBasis i, v r⟫_ℝ‖^2 = K (i.1⁻¹ / r) * ‖⟪T.spectralBasis i, u⟫_ℝ‖^2) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r⁻¹ * ‖v r‖^2)) =
      ENNReal.ofReal (∫ z in Ioi (0 : ℝ), z⁻¹ * K z) * ENNReal.ofReal (‖u‖^2) := by
  letI : Countable T.SpectralIndex := T.countable_spectralIndex
  let F (i : T.SpectralIndex) (r : ℝ) :=
    ENNReal.ofReal (r⁻¹ * K (i.1⁻¹ / r)) * ENNReal.ofReal (‖⟪T.spectralBasis i, u⟫_ℝ‖^2)
  have hM (i : T.SpectralIndex) : Measurable (F i) :=
    (measurable_id.inv.mul (hKm.comp (measurable_const.div measurable_id))).ennreal_ofReal.mul_const _
  have hPt (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      ENNReal.ofReal (r⁻¹ * ‖v r‖^2) = ∑' i, F i r := by
    have h₀ : 0 ≤ r⁻¹ := inv_nonneg.mpr (le_of_lt hr)
    rw [ENNReal.ofReal_mul h₀, ← (T.spectralBasis).tsum_norm_inner_sq (v r),
      ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) ((T.spectralBasis).summable_norm_inner_sq (v r)),
      ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro i
    have hν := inv_pos.mpr (T.spectralValue_pos i)
    rw [hCoeff r hr i, ENNReal.ofReal_mul (hK _ (div_pos hν hr))]
    change _ = ENNReal.ofReal (r⁻¹ * K (i.1⁻¹/r)) * ENNReal.ofReal (‖⟪T.spectralBasis i,u⟫_ℝ‖^2)
    rw [ENNReal.ofReal_mul h₀, mul_assoc]
  rw [setLIntegral_congr_fun measurableSet_Ioi hPt,
    lintegral_tsum (fun i => (hM i).aemeasurable)]
  have hInt (i : T.SpectralIndex) :
      (∫⁻ r in Ioi (0 : ℝ), F i r) =
        ENNReal.ofReal (∫ z in Ioi (0 : ℝ), z⁻¹ * K z) *
          ENNReal.ofReal (‖⟪T.spectralBasis i,u⟫_ℝ‖^2) := by
    change (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r⁻¹ * K (i.1⁻¹ / r)) *
        ENNReal.ofReal (‖⟪T.spectralBasis i,u⟫_ℝ‖^2)) = _
    have hm : Measurable (fun r : ℝ => ENNReal.ofReal (r⁻¹ * K (i.1⁻¹ / r))) :=
      (measurable_id.inv.mul (hKm.comp (measurable_const.div measurable_id))).ennreal_ofReal
    rw [lintegral_mul_const _ hm,
      normal_chain_scalar_frequency_lintegral (inv_pos.mpr (T.spectralValue_pos i)) K hK hJ]
  simp_rw [hInt]
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
    ((T.spectralBasis).summable_norm_inner_sq u), (T.spectralBasis).tsum_norm_inner_sq u]

/-- Exact integrated mass of the true normalized Hilbert filter. -/
theorem normal_chain_spectral_integral_mass (T : Normal.PositiveCompact H)
    (u : H) (p : ℕ) (hp : 2 ≤ p) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r⁻¹ * ‖normalChainResolventFilter T r⁻¹ p 0 u‖^2)) =
      ENNReal.ofReal (∫ z in Ioi (0 : ℝ), (scalarFilter p z)^2 / z) * ENNReal.ofReal (‖u‖^2) := by
  let K (z : ℝ) := (scalarFilter p z)^2
  have hM : Measurable (scalarFilter p) := by
    unfold scalarFilter
    exact (((measurable_id.div ((measurable_const.add measurable_id).pow_const (2 : ℕ))).pow_const p).const_mul _)
  have hJ : 0 < ∫ z in Ioi (0 : ℝ), z⁻¹ * K z := by
    simpa only [K, div_eq_mul_inv, mul_comm] using scalarFilter_mass_pos p hp
  let v (r : ℝ) := normalChainResolventFilter T r⁻¹ p 0 u
  have hCoef (r : ℝ) (hr : 0 < r) (i : T.SpectralIndex) :
      ‖⟪T.spectralBasis i, v r⟫_ℝ‖^2 =
        K (i.1⁻¹ / r) * ‖⟪T.spectralBasis i, u⟫_ℝ‖^2 := by
    have hEq : (T.spectralBasis).repr (v r) i =
        scalarFilter p (i.1⁻¹/r) * (T.spectralBasis).repr u i := by
      simpa only [v, normalChainResolventFilter, add_zero, sub_zero, Int.toNat_natCast] using
        (normal_chain_beta_filter_coefficients T hr p (by omega) u i).1
    rw [← HilbertBasis.repr_apply_apply, hEq, norm_mul, mul_pow,
      HilbertBasis.repr_apply_apply, Real.norm_eq_abs (scalarFilter p _), sq_abs]
  have h := normal_chain_spectral_parseval_integral T u v K (hM.pow_const (2 : ℕ))
    (fun z _ => sq_nonneg (scalarFilter p z)) hJ hCoef
  simpa only [v, K, div_eq_mul_inv, mul_comm] using h

/-- The exact integrated defect of the once-shifted filter relative to
the unshifted filter, on the actual normal Hilbert space. -/
theorem normal_chain_spectral_integral_mismatch (T : Normal.PositiveCompact H)
    (u : H) (p : ℕ) (hp : 2 ≤ p) :
    let w (r : ℝ) := normalChainBalanced (T.P r⁻¹).toLinearMap (T.R r⁻¹).toLinearMap
      p (p-1) (p+1) u - normalChainBalanced (T.P r⁻¹).toLinearMap (T.R r⁻¹).toLinearMap p p p u
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r⁻¹ * ‖w r‖^2)) =
      ENNReal.ofReal ((4 * (p : ℝ) + 2) / ((2 * (p : ℝ) - 1) * (2 * (p : ℝ) - 2)) *
        (∫ z in Ioi (0 : ℝ), (scalarFilter p z)^2 / z)) * ENNReal.ofReal (‖u‖^2) := by
  let K (z : ℝ) := ((z-1) * scalarFilter p z)^2
  have hM : Measurable (scalarFilter p) := by
    unfold scalarFilter
    exact (((measurable_id.div ((measurable_const.add measurable_id).pow_const (2 : ℕ))).pow_const p).const_mul _)
  have hKm : Measurable K := ((measurable_id.sub_const 1).mul hM).pow_const _
  have hMass : 0 < ∫ z in Ioi (0 : ℝ), K z / z := by
    rw [show (∫ z in Ioi (0 : ℝ), K z / z) =
      ((4 * (p : ℝ) + 2) / ((2 * (p : ℝ) - 1) * (2 * (p : ℝ) - 2))) *
        ∫ z in Ioi (0 : ℝ), (scalarFilter p z)^2 / z from integral_scalarFilter_mismatch p hp]
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
    exact mul_pos (div_pos (by linarith) (mul_pos (by linarith) (by linarith))) (scalarFilter_mass_pos p hp)
  have hJ : 0 < ∫ z in Ioi (0 : ℝ), z⁻¹ * K z := by
    simpa only [div_eq_mul_inv, mul_comm] using hMass
  let v (r : ℝ) := normalChainBalanced (T.P r⁻¹).toLinearMap (T.R r⁻¹).toLinearMap
      p (p-1) (p+1) u - normalChainBalanced (T.P r⁻¹).toLinearMap (T.R r⁻¹).toLinearMap p p p u
  have hCoef (r : ℝ) (hr : 0 < r) (i : T.SpectralIndex) :
      ‖⟪T.spectralBasis i, v r⟫_ℝ‖^2 =
        K (i.1⁻¹ / r) * ‖⟪T.spectralBasis i, u⟫_ℝ‖^2 := by
    have hEq : (T.spectralBasis).repr (v r) i =
        ((i.1⁻¹/r-1)*scalarFilter p (i.1⁻¹/r)) * (T.spectralBasis).repr u i :=
      (normal_chain_beta_filter_coefficients T hr p (by omega) u i).2
    rw [← HilbertBasis.repr_apply_apply, hEq, norm_mul, mul_pow,
      HilbertBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  have h := normal_chain_spectral_parseval_integral T u v K hKm
    (fun z _ => sq_nonneg ((z-1)*scalarFilter p z)) hJ hCoef
  have hEq : (∫ z in Ioi (0 : ℝ), z⁻¹ * K z) =
      ((4 * (p : ℝ) + 2) / ((2 * (p : ℝ) - 1) * (2 * (p : ℝ) - 2))) *
        (∫ z in Ioi (0 : ℝ), (scalarFilter p z)^2 / z) := by
    simpa only [K, div_eq_mul_inv, mul_comm] using integral_scalarFilter_mismatch p hp
  change (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r⁻¹ * ‖v r‖^2)) = _
  rw [h, hEq]

end YauGap.Spectral
