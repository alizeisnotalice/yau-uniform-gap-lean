module

public import YauGap.Rotation.ExponentialRadialGreen
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section

open MeasureTheory Set Real Filter

namespace YauGap.Rotation

/-- The compact kernel solves the actual one-dimensional radial weak equation.
The term at the pole is the total mass of the averaged density. -/
theorem radialCompactGreen_weak (n : ℕ) {ω t : ℝ} {k φ : ℝ → ℝ}
    (hω : 0 < ω) (ht : 0 < t) (htπ : t ≤ π / 2)
    (hkint : IntegrableOn (fun a ↦ k a * (ω * Real.sin a ^ n)) (Icc 0 t))
    (hφ : AbsolutelyContinuousOnInterval φ 0 t) :
    (∫ a in Ioo 0 t, (deriv (radialCompactGreen n ω t k) a * (ω * Real.sin a ^ n)) * deriv φ a) =
      φ 0 * (∫ a in 0..t, k a * (ω * Real.sin a ^ n)) -
        ∫ a in 0..t, (k a * (ω * Real.sin a ^ n)) * φ a := by
  let w := fun a : ℝ ↦ k a * (ω * Real.sin a ^ n)
  let F := fun l : ℝ ↦ ∫ a in t..l, w a
  have hInt : IntervalIntegrable w volume 0 t :=
    (show IntegrableOn w (uIcc 0 t) by rwa [uIcc_of_le ht.le]).intervalIntegrable
  have hFAC : AbsolutelyContinuousOnInterval F 0 t :=
    hInt.absolutelyContinuousOnInterval_intervalIntegral (c := t) right_mem_uIcc
  have hD :
      (∫ a in 0..t, deriv F a * φ a) = ∫ a in 0..t, w a * φ a := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hInt.ae_hasDerivAt_integral] with a ha hu
    rw [(ha (uIoc_subset_uIcc hu) t right_mem_uIcc).deriv]
  have hParts := hFAC.integral_mul_deriv_eq_deriv_mul hφ
  have hF0 : F 0 = -(∫ a in 0..t, w a) := intervalIntegral.integral_symm 0 t
  have hFt : F t = 0 := intervalIntegral.integral_same
  rw [hF0, hFt, zero_mul, hD] at hParts
  have hSet : (∫ a in Ioo 0 t, F a * deriv φ a) =
      0 - -(∫ a in 0..t, w a) * φ 0 - ∫ a in 0..t, w a * φ a := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
    exact hParts
  calc
    _ = ∫ a in Ioo 0 t, F a * deriv φ a := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      change deriv (radialCompactGreen n ω t k) a * (ω * Real.sin a ^ n) * deriv φ a = _
      rw [(radialCompactGreen_hasDerivAt n hω htπ ha.1 ha.2 hkint).deriv]
      have hSin := Real.sin_pos_of_pos_of_lt_pi ha.1
        (ha.2.trans (htπ.trans_lt (by linarith [Real.pi_pos])))
      have hDen := mul_pos hω (pow_pos hSin n)
      rw [radialRotationFlux, ← neg_div, div_mul_cancel₀ _ hDen.ne']
      change -(∫ a' in a..t, w a') * deriv φ a = _
      rw [← intervalIntegral.integral_symm]
    _ = _ := by
      change _ = φ 0 * (∫ a in 0..t, w a) - ∫ a in 0..t, w a * φ a
      rw [hSet]
      ring

/-- Unit total mass gives the pole evaluation minus the averaged charge. -/
theorem radialCompactGreen_weak_probability (n : ℕ) {ω t : ℝ} {k φ : ℝ → ℝ}
    (hω : 0 < ω) (ht : 0 < t) (htπ : t ≤ π / 2)
    (hkint : IntegrableOn (fun a ↦ k a * (ω * Real.sin a ^ n)) (Icc 0 t))
    (hφ : AbsolutelyContinuousOnInterval φ 0 t)
    (hMass : ∫ a in 0..t, k a * (ω * Real.sin a ^ n) = 1) :
    (∫ a in Ioo 0 t, (deriv (radialCompactGreen n ω t k) a * (ω * Real.sin a ^ n)) * deriv φ a) =
      φ 0 - ∫ a in 0..t, (k a * (ω * Real.sin a ^ n)) * φ a := by
  rw [radialCompactGreen_weak n hω ht htπ hkint hφ, hMass, mul_one]

end YauGap.Rotation
