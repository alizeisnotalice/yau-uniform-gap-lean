module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace YauGap.Sampling

/-- The explicit solution of `ξ' = 1 + n ξ` used by the intrinsic heat
barrier at a comparison radius `ρ`. -/
noncomputable def volumeHeatBarrierRadius (n : ℕ) (ρ t : ℝ) : ℝ :=
  ρ ^ 2 * Real.exp ((n : ℝ) * t) + (Real.exp ((n : ℝ) * t) - 1) / n

@[simp] theorem volumeHeatBarrierRadius_zero (n : ℕ) (ρ : ℝ) :
    volumeHeatBarrierRadius n ρ 0 = ρ ^ 2 := by
  simp [volumeHeatBarrierRadius]

theorem hasDerivAt_volumeHeatBarrierRadius {n : ℕ} (hn : 0 < n) (ρ t : ℝ) :
    HasDerivAt (volumeHeatBarrierRadius n ρ)
      (1 + (n : ℝ) * volumeHeatBarrierRadius n ρ t) t := by
  have h_n : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h_exp : HasDerivAt (fun s : ℝ => Real.exp ((n : ℝ) * s))
      (Real.exp ((n : ℝ) * t) * (n : ℝ)) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (n : ℝ)).exp
  have h := (h_exp.const_mul (ρ ^ 2)).add ((h_exp.sub_const 1).div_const (n : ℝ))
  have h_coefficient : 1 + (n : ℝ) * volumeHeatBarrierRadius n ρ t =
      ρ ^ 2 * (Real.exp ((n : ℝ) * t) * n) + Real.exp ((n : ℝ) * t) * n / n := by
    unfold volumeHeatBarrierRadius
    field_simp [h_n]
    <;> ring
  rw [h_coefficient]
  exact h

theorem time_le_volumeHeatBarrierRadius {n : ℕ} (hn : 0 < n) (ρ : ℝ) {t : ℝ} :
    t ≤ volumeHeatBarrierRadius n ρ t := by
  have h_n : (0 : ℝ) < n := by exact_mod_cast hn
  have h_exp := Real.add_one_le_exp ((n : ℝ) * t)
  have ht : t ≤ (Real.exp ((n : ℝ) * t) - 1) / n := by
    apply (le_div_iff₀ h_n).2
    linarith
  exact ht.trans (le_add_of_nonneg_left (show 0 ≤ ρ ^ 2 * Real.exp ((n : ℝ) * t) by positivity))

/-- The explicit function of squared chord distance that serves as the
short-time heat supersolution. -/
noncomputable def volumeHeatBarrier (n : ℕ) (ρ t w : ℝ) : ℝ :=
  Real.exp (1 / 4 + (n : ℝ) ^ 2 * t / 2) * ρ ^ n *
      (volumeHeatBarrierRadius n ρ t) ^ (-(n : ℝ) / 2) *
      Real.exp (-w / (4 * volumeHeatBarrierRadius n ρ t))

theorem sq_rpow_neg_nat_half {n : ℕ} {a : ℝ} (ha : 0 < a) :
    (a ^ (2 : ℕ)) ^ (-(n : ℝ) / 2) = (a ^ n)⁻¹ := by
  rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]
  norm_num only [Nat.cast_ofNat]
  rw [show (2 : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by ring, Real.rpow_neg ha.le, Real.rpow_natCast]

/-- At time zero the barrier dominates the indicator of the chord ball. -/
theorem one_le_volumeHeatBarrier_zero {n : ℕ} {ρ w : ℝ} (hρ : 0 < ρ)
    (hw : w ≤ ρ ^ 2) : 1 ≤ volumeHeatBarrier n ρ 0 w := by
  rw [volumeHeatBarrier, volumeHeatBarrierRadius_zero, sq_rpow_neg_nat_half hρ,
    mul_zero, zero_div, add_zero, mul_assoc (Real.exp (1 / 4)), mul_inv_cancel₀ (pow_ne_zero _ hρ.ne'),
    mul_one, ← Real.exp_add]
  have h : w / (4 * ρ ^ 2) ≤ 1 / 4 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have h₀ : 0 ≤ 1 / 4 + -w / (4 * ρ ^ 2) := by
    rw [neg_div, ← sub_eq_add_neg]
    exact sub_nonneg.2 h
  simpa only [Real.exp_zero] using Real.exp_monotone h₀

/-- The exact scalar supersolution residual after substitution of the
minimal chord-distance Laplacian. The final term is the actual square
of its intrinsic gradient in the geometric application. -/
theorem volumeHeatBarrier_residual_nonneg (n : ℕ) {ξ w g : ℝ}
    (hξ : 0 < ξ) (hg : g ≤ 4 * w) :
    0 ≤ (n : ℝ) ^ 2 / 2 - (n : ℝ) * (1 + (n : ℝ) * ξ) / (2 * ξ) +
      (2 * (n : ℝ) - (n : ℝ) * w) / (4 * ξ) +
      w * (1 + (n : ℝ) * ξ) / (4 * ξ ^ 2) - g / (16 * ξ ^ 2) := by
  have h_eq : (n : ℝ) ^ 2 / 2 - (n : ℝ) * (1 + (n : ℝ) * ξ) / (2 * ξ) +
      (2 * (n : ℝ) - (n : ℝ) * w) / (4 * ξ) +
      w * (1 + (n : ℝ) * ξ) / (4 * ξ ^ 2) - g / (16 * ξ ^ 2) =
      (4 * w - g) / (16 * ξ ^ 2) := by
    field_simp [hξ.ne']
    <;> ring
  rw [h_eq]
  positivity [sub_nonneg.2 hg]

/-- At time `r²` the barrier has the uniform `n`-power small-ball bound.
It neither uses nor depends on the area of the initial trace ball. -/
theorem volumeHeatBarrier_at_square_le {n : ℕ} (hn : 0 < n)
    {ρ r w : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hrsmall : r ≤ 1) (hw : 0 ≤ w) :
    volumeHeatBarrier n ρ (r ^ 2) w ≤
      Real.exp (1 / 4 + (n : ℝ) ^ 2 / 2) * (ρ / r) ^ n := by
  let ξ := volumeHeatBarrierRadius n ρ (r ^ 2)
  have hξ : r ^ 2 ≤ ξ := time_le_volumeHeatBarrierRadius hn ρ
  have hξ0 : 0 < ξ := (sq_pos_of_pos hr).trans_le hξ
  have hpow : ξ ^ (-(n : ℝ) / 2) ≤ (r ^ n)⁻¹ := by
    rw [← sq_rpow_neg_nat_half hr]
    exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr) hξ
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg n)) (by norm_num))
  have h_exp1 : Real.exp (-w / (4 * ξ)) ≤ 1 := Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hw) (by positivity))
  have h_exp2 : Real.exp (1 / 4 + (n : ℝ) ^ 2 * r ^ 2 / 2) ≤
      Real.exp (1 / 4 + (n : ℝ) ^ 2 / 2) := by
    apply Real.exp_le_exp.2
    have h_r := pow_le_pow_left₀ hr.le hrsmall 2
    nlinarith [mul_le_mul_of_nonneg_left h_r (sq_nonneg (n : ℝ))]
  change Real.exp (1 / 4 + (n : ℝ) ^ 2 * r ^ 2 / 2) * ρ ^ n *
      ξ ^ (-(n : ℝ) / 2) * Real.exp (-w / (4 * ξ)) ≤ _
  calc
    _ ≤ Real.exp (1 / 4 + (n : ℝ) ^ 2 / 2) * ρ ^ n * (r ^ n)⁻¹ * 1 := by
      gcongr
    _ = _ := by rw [mul_one, div_pow, div_eq_mul_inv (ρ ^ n) (r ^ n), mul_assoc]


/-- First derivative in squared chord distance, including at distance
zero where the squared distance itself is smooth. -/
theorem hasDerivAt_volumeHeatBarrier_distance (n : ℕ) (ρ t w : ℝ) :
    HasDerivAt (volumeHeatBarrier n ρ t)
      (-(1 / (4 * volumeHeatBarrierRadius n ρ t)) * volumeHeatBarrier n ρ t w) w := by
  let ξ := volumeHeatBarrierRadius n ρ t
  let C := Real.exp (1 / 4 + (n : ℝ) ^ 2 * t / 2) * ρ ^ n * ξ ^ (-(n : ℝ) / 2)
  have h_exp : HasDerivAt (fun s : ℝ => Real.exp (-s / (4 * ξ)))
      (Real.exp (-w / (4 * ξ)) * (-1 / (4 * ξ))) w :=
    (((hasDerivAt_id w).neg).div_const _).exp
  have h := h_exp.const_mul C
  change HasDerivAt (fun s => C * Real.exp (-s / (4 * ξ)))
    (-(1 / (4 * ξ)) * (C * Real.exp (-w / (4 * ξ)))) w
  have h_eq : -(1 / (4 * ξ)) * (C * Real.exp (-w / (4 * ξ))) =
      C * (Real.exp (-w / (4 * ξ)) * (-1 / (4 * ξ))) := by ring
  rw [h_eq]
  exact h

/-- Second derivative in the squared chord distance. -/
theorem hasDerivAt_deriv_volumeHeatBarrier_distance (n : ℕ) (ρ t w : ℝ) :
    HasDerivAt (deriv (volumeHeatBarrier n ρ t))
      ((1 / (4 * volumeHeatBarrierRadius n ρ t)) ^ 2 * volumeHeatBarrier n ρ t w) w := by
  let a := 1 / (4 * volumeHeatBarrierRadius n ρ t)
  have h_eq : deriv (volumeHeatBarrier n ρ t) = fun w => -a * volumeHeatBarrier n ρ t w :=
    funext fun w => (hasDerivAt_volumeHeatBarrier_distance n ρ t w).deriv
  rw [h_eq]
  have h := (hasDerivAt_volumeHeatBarrier_distance n ρ t w).const_mul (-a)
  convert h using 1
  change a ^ 2 * volumeHeatBarrier n ρ t w = -a * (-a * volumeHeatBarrier n ρ t w)
  ring

/-- The barrier time derivative, expressed as the barrier times its
explicit logarithmic derivative. -/
theorem hasDerivAt_volumeHeatBarrier_time {n : ℕ} (hn : 0 < n) (ρ t w : ℝ)
    (hξ : 0 < volumeHeatBarrierRadius n ρ t) :
    HasDerivAt (fun s => volumeHeatBarrier n ρ s w)
      (volumeHeatBarrier n ρ t w * ((n : ℝ) ^ 2 / 2 -
        (n : ℝ) * (1 + (n : ℝ) * volumeHeatBarrierRadius n ρ t) /
          (2 * volumeHeatBarrierRadius n ρ t) +
        w * (1 + (n : ℝ) * volumeHeatBarrierRadius n ρ t) /
          (4 * (volumeHeatBarrierRadius n ρ t) ^ 2))) t := by
  let ξ (s : ℝ) := volumeHeatBarrierRadius n ρ s
  let ξ' : ℝ := 1 + (n : ℝ) * ξ t
  let a : ℝ := (n : ℝ) ^ 2 / 2
  let k : ℝ := -(n : ℝ) / 2
  have hξd : HasDerivAt ξ ξ' t := hasDerivAt_volumeHeatBarrierRadius hn ρ t
  have h_exp_1 : HasDerivAt (fun s : ℝ => Real.exp (1 / 4 + (n : ℝ) ^ 2 * s / 2))
      (Real.exp (1 / 4 + (n : ℝ) ^ 2 * t / 2) * a) t := by
    simpa only [id_eq, mul_one, a] using
      ((((hasDerivAt_id t).const_mul ((n : ℝ) ^ 2)).div_const 2).const_add (1 / 4)).exp
  have h_power_raw := hξd.rpow_const (p := k) (Or.inl hξ.ne')
  have h_pow_eq : ξ t ^ (k - 1) = ξ t ^ k / ξ t := by
    rw [Real.rpow_sub hξ, Real.rpow_one]
  rw [h_pow_eq] at h_power_raw
  have h_exp_2_raw := ((hasDerivAt_const t (-w)).div (hξd.const_mul 4)
    (by positivity : 4 * ξ t ≠ 0)).exp
  have h_exp_2 : HasDerivAt (fun s => Real.exp (-w / (4 * ξ s)))
      (Real.exp (-w / (4 * ξ t)) * (w * ξ' / (4 * (ξ t) ^ 2))) t := by
    have h_eq : w * ξ' / (4 * ξ t ^ 2) =
        (0 * (4 * ξ t) - -w * (4 * ξ')) / (4 * ξ t) ^ 2 := by
      field_simp [show ξ t ≠ 0 from hξ.ne']
      <;> ring
    rw [h_eq]
    exact h_exp_2_raw
  have h := (((h_exp_1.mul_const (ρ ^ n)).mul h_power_raw).mul h_exp_2)
  convert h using 1
  · rfl
  · simp only [volumeHeatBarrier, Pi.mul_apply]
    dsimp only [ξ, ξ', a, k]
    field_simp [hξ.ne']
    <;> ring

end YauGap.Sampling
