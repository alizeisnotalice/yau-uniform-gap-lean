module

public import YauGap.Sampling.DensityRadius
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Find

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Metric Set

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The shell radii in the weighted volume estimate, increasing from
`2*r` towards `3*r`. -/
noncomputable def volumeShellRadius (r : ℝ) (k : ℕ) : ℝ :=
  3 * r - r / (2 : ℝ) ^ k

/-- The gap between two consecutive shell radii. -/
noncomputable def volumeShellWidth (r : ℝ) (k : ℕ) : ℝ :=
  r / (2 : ℝ) ^ (k + 1)

theorem volumeShellRadius_zero (r : ℝ) : volumeShellRadius r 0 = 2 * r := by
  simp [volumeShellRadius]
  ring

theorem volumeShellRadius_bounds {r : ℝ} (hr : 0 < r) (k : ℕ) :
    2 * r ≤ volumeShellRadius r k ∧ volumeShellRadius r k < 3 * r := by
  have hp : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hle : r / (2 : ℝ) ^ k ≤ r := div_le_self hr.le hp
  have hpos : 0 < r / (2 : ℝ) ^ k := by positivity
  dsimp [volumeShellRadius]
  constructor <;> linarith

theorem volumeShellRadius_succ (r : ℝ) (k : ℕ) :
    volumeShellRadius r (k + 1) = volumeShellRadius r k + volumeShellWidth r k := by
  dsimp [volumeShellRadius, volumeShellWidth]
  rw [pow_succ]
  field_simp
  ring

/-- A bounded mass sequence has a first shell with the prescribed upper
bound. Its current mass is bounded below by the preceding failure, or by
the initial bound if the first shell is zero. -/
theorem exists_first_volume_shell (mass : ℕ → ℝ) {m cap : ℝ}
    (hm : 0 < m) (hcap : ∀ k, mass k ≤ cap) (hzero : m ≤ mass 0) :
    ∃ k : ℕ, (2 : ℝ) ^ k * m ≤ mass k ∧
      mass (k + 1) ≤ (2 : ℝ) ^ (k + 1) * m ∧
      ∀ j < k, (2 : ℝ) ^ (j + 1) * m < mass (j + 1) := by
  classical
  have hpow : Tendsto (fun k : ℕ => (2 : ℝ) ^ (k + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨k₀, hk₀⟩ := (hpow.eventually_ge_atTop (cap / m)).exists
  have hE : ∃ k, mass (k + 1) ≤ (2 : ℝ) ^ (k + 1) * m :=
    ⟨k₀, (hcap (k₀ + 1)).trans ((div_le_iff₀ hm).1 hk₀)⟩
  let k := Nat.find hE
  have hfirst (j : ℕ) (hj : j < k) : (2 : ℝ) ^ (j + 1) * m < mass (j + 1) :=
    lt_of_not_ge (Nat.find_min hE hj)
  refine ⟨k, ?_, Nat.find_spec hE, hfirst⟩
  by_cases hk : k = 0
  · simpa only [hk, pow_zero, one_mul] using hzero
  · have hj : k - 1 < k := by omega
    have hjk : k - 1 + 1 = k := by omega
    simpa only [hjk] using (hfirst (k - 1) hj).le

/-- Apply the first-shell selection to the closed balls of §4.1. A critical
radius in `[r,2*r)` supplies the initial mass, even if the mass then grows
arbitrarily rapidly between successive shell radii. -/
theorem exists_density_volume_shell (μ : Measure X) [IsFiniteMeasure μ]
    {n : ℕ} {σ d₀ r a : ℝ} (x : X)
    (hσ : 0 < σ) (hd₀ : 0 < d₀) (hr : 0 < r) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hmin : r ≤ densityRadius μ n σ d₀ x) (hmax : densityRadius μ n σ d₀ x < 2 * r)
    (hcap : 2 * r < d₀) :
    ∃ k : ℕ,
      (2 : ℝ) ^ k * (a * σ * r ^ (n - 1)) ≤ μ.real (closedBall x (volumeShellRadius r k)) ∧
      μ.real (closedBall x (volumeShellRadius r (k + 1))) ≤
        (2 : ℝ) ^ (k + 1) * (a * σ * r ^ (n - 1)) ∧
      ∀ j < k, (2 : ℝ) ^ (j + 1) * (a * σ * r ^ (n - 1)) <
        μ.real (closedBall x (volumeShellRadius r (j + 1))) := by
  refine exists_first_volume_shell (fun k => μ.real (closedBall x (volumeShellRadius r k)))
    (cap := μ.real univ) (by positivity)
    (fun _ => measureReal_mono (subset_univ _) (measure_ne_top μ _)) ?_
  rw [volumeShellRadius_zero]
  have hthreshold := threshold_le_closedBall_above_densityRadius hσ.le hd₀.le
    (hmax.trans hcap) hmax
  have hnonneg : 0 ≤ σ * (densityRadius μ n σ d₀ x) ^ (n - 1) :=
    mul_nonneg hσ.le (pow_nonneg (hr.le.trans hmin) _)
  have hreal : σ * (densityRadius μ n σ d₀ x) ^ (n - 1) ≤ μ.real (closedBall x (2 * r)) := by
    simpa [Measure.real, ENNReal.toReal_ofReal hnonneg] using
      (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top μ _)).2 hthreshold
  calc
    a * σ * r ^ (n - 1) ≤ 1 * σ * r ^ (n - 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha₁ hσ.le) (pow_nonneg hr.le _)
    _ ≤ σ * (densityRadius μ n σ d₀ x) ^ (n - 1) := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hmin _) hσ.le
    _ ≤ μ.real (closedBall x (2 * r)) := hreal

/-- The next shell controls the mass of small balls centered anywhere in
the selected shell. The estimate retains the threshold multiplier `a`. -/
theorem closedBall_growth_in_volume_shell (μ : Measure X) [IsFiniteMeasure μ]
    (n k : ℕ) {σ d₀ A r a l : ℝ} {x y : X}
    (hn : 0 < n) (hA : 0 ≤ A) (hr : 0 < r) (hrd : r ≤ d₀)
    (hmon : RadialMassGrowth μ n d₀ A)
    (hy : y ∈ closedBall x (volumeShellRadius r k)) (hl : 0 < l)
    (hlw : l ≤ volumeShellWidth r k)
    (hnext : μ.real (closedBall x (volumeShellRadius r (k + 1))) ≤
      (2 : ℝ) ^ (k + 1) * (a * σ * r ^ (n - 1))) :
    μ.real (closedBall y l) ≤ (A * a * ((2 : ℝ) ^ (k + 1)) ^ (n + 1)) *
      (σ / r) * l ^ n := by
  let T := (2 : ℝ) ^ (k + 1)
  have hT : 0 < T := by dsimp [T]; positivity
  have hT₁ : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hw : 0 < volumeShellWidth r k := by dsimp [volumeShellWidth]; positivity
  have hwd : volumeShellWidth r k ≤ d₀ := (div_le_self hr.le hT₁).trans hrd
  have hsub : closedBall y (volumeShellWidth r k) ⊆ closedBall x (volumeShellRadius r (k + 1)) := by
    apply closedBall_subset_closedBall'
    rw [volumeShellRadius_succ]
    linarith [mem_closedBall.1 hy]
  have hmass := (measureReal_mono hsub (measure_ne_top μ _)).trans hnext
  have hpn : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have hrn : r ^ n = r ^ (n - 1) * r := by nth_rw 1 [← hpn]; rw [pow_succ]
  calc
    μ.real (closedBall y l) ≤ A * (l / volumeShellWidth r k) ^ n *
        μ.real (closedBall y (volumeShellWidth r k)) :=
      hmon y l (volumeShellWidth r k) hl hlw hwd
    _ ≤ A * (l / volumeShellWidth r k) ^ n * (T * (a * σ * r ^ (n - 1))) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = (A * a * T ^ (n + 1)) * (σ / r) * l ^ n := by
      change A * (l / (r / T)) ^ n * (T * (a * σ * r ^ (n - 1))) = _
      rw [show l / (r / T) = (l * T) / r by field_simp, div_pow, mul_pow, hrn, pow_succ T n]
      field_simp [hr.ne']

/-- The next-shell mass bound supplies the lower endpoint of (4.3) for
every trace point in the current shell ball. -/
theorem densityRadius_lower_in_volume_shell (μ : Measure X) [IsFiniteMeasure μ]
    (n k : ℕ) {σ d₀ A r a : ℝ} {x y : X}
    (hn : 0 < n) (hσ : 0 < σ) (hA : 0 ≤ A) (ha : 0 ≤ a) (hr : 0 < r) (hrd : r ≤ d₀)
    (hmon : RadialMassGrowth μ n d₀ A)
    (hy : y ∈ closedBall x (volumeShellRadius r k))
    (hnext : μ.real (closedBall x (volumeShellRadius r (k + 1))) ≤
      (2 : ℝ) ^ (k + 1) * (a * σ * r ^ (n - 1))) :
    r / ((1 + A * a) * ((2 : ℝ) ^ (k + 1)) ^ (n + 1)) ≤ densityRadius μ n σ d₀ y := by
  let T := (2 : ℝ) ^ (k + 1)
  let C := A * a * T ^ (n + 1)
  let W := (1 + A * a) * T ^ (n + 1)
  have hT₁ : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hT : 0 < T := zero_lt_one.trans_le hT₁
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hTW : T ≤ W := by
    calc
      T ≤ T ^ (n + 1) := by
        simpa using pow_le_pow_right₀ hT₁ (show 1 ≤ n + 1 by omega)
      _ ≤ W := le_mul_of_one_le_left (pow_nonneg hT.le _) (by
        linarith [mul_nonneg hA ha])
  have hCW : C ≤ W := by
    dsimp [C, W]
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hT.le _)
  have hrW : r / W ≤ r / T := div_le_div_of_nonneg_left hr.le hT hTW
  change r / W ≤ densityRadius μ n σ d₀ y
  apply le_densityRadius_of_subcritical (hrW.trans ((div_le_self hr.le hT₁).trans hrd))
  intro l hl hlW
  have hlT : l ≤ volumeShellWidth r k := hlW.le.trans hrW
  have hlr : C * l / r < 1 := by
    apply (div_lt_one hr).2
    calc
      C * l ≤ W * l := mul_le_mul_of_nonneg_right hCW hl.le
      _ < r := by
        simpa [mul_comm] using (lt_div_iff₀ hW).1 hlW
  have hpow : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have hmass : μ.real (closedBall y l) < σ * l ^ (n - 1) := by
    calc
      μ.real (closedBall y l) ≤ C * (σ / r) * l ^ n :=
        closedBall_growth_in_volume_shell μ n k hn hA hr hrd hmon hy hl hlT hnext
      _ = (C * l / r) * (σ * l ^ (n - 1)) := by
        nth_rw 1 [← hpow]
        rw [pow_succ]
        ring
      _ < σ * l ^ (n - 1) := mul_lt_of_lt_one_left (by positivity) hlr
  apply (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).1
  simpa [Measure.real, ENNReal.toReal_ofReal (show 0 ≤ σ * l ^ (n - 1) by positivity)] using hmass

/-- The upper endpoint of (4.3), uniform in the selected shell index.
Containment of the original critical ball and radial growth give a
critical ball at the new center unless the cap already gives the bound. -/
theorem densityRadius_upper_in_volume_shell [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (n k : ℕ) {σ d₀ A r : ℝ} {x y : X}
    (hn : 0 < n) (hσ : 0 < σ) (hd₀ : 0 < d₀) (hr : 0 < r) (hA : 1 ≤ A)
    (hmon : RadialMassGrowth μ n d₀ A) (hmin : r ≤ densityRadius μ n σ d₀ x)
    (hmax : densityRadius μ n σ d₀ x < 2 * r) (hcap : 2 * r < d₀)
    (hy : y ∈ closedBall x (volumeShellRadius r k)) :
    densityRadius μ n σ d₀ y ≤ (A * 5 ^ n) * r := by
  let d := densityRadius μ n σ d₀ x
  let R := (A * 5 ^ n) * r
  have hd : 0 < d := hr.trans_le hmin
  have hAp : 0 < A := by linarith
  have hR : 0 < R := by dsimp [R]; positivity
  change densityRadius μ n σ d₀ y ≤ R
  by_cases hcapR : d₀ ≤ R
  · exact (densityRadius_le_cap μ n σ d₀ y hd₀.le).trans hcapR
  have hRd := lt_of_not_ge hcapR
  have hpowFive : (5 : ℝ) ≤ 5 ^ n := by
    simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 5 by norm_num) (show 1 ≤ n by omega)
  have h₅r : 5 * r ≤ R :=
    (mul_le_mul_of_nonneg_right hpowFive hr.le).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hA) hr.le)
  have hcrit := densityRadius_critical_of_lt_cap hσ.le hd₀.le hd (hmax.trans hcap)
  have hcritReal : σ * d ^ (n - 1) ≤ μ.real (closedBall x d) := by
    simpa [Measure.real, d, ENNReal.toReal_ofReal (show 0 ≤ σ * d ^ (n - 1) by positivity)]
      using (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top μ _)).2 hcrit.2
  have hsub : closedBall x d ⊆ closedBall y (5 * r) := by
    apply closedBall_subset_closedBall'
    rw [dist_comm x y]
    change d < 2 * r at hmax
    linarith [mem_closedBall.1 hy, (volumeShellRadius_bounds hr k).2]
  have hmass : σ * r ^ (n - 1) ≤ A * (5 * r / R) ^ n * μ.real (closedBall y R) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hmin _) hσ.le).trans
      (hcritReal.trans ((measureReal_mono hsub (measure_ne_top μ _)).trans
        (hmon y (5 * r) R (by positivity) h₅r hRd.le)))
  have hp : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have hrpow : r ^ n = r ^ (n - 1) * r := by nth_rw 1 [← hp]; rw [pow_succ]
  have hRpow : R ^ n = R ^ (n - 1) * R := by nth_rw 1 [← hp]; rw [pow_succ]
  have hscale : (A * (5 * r / R) ^ n) * (σ * R ^ (n - 1)) = σ * r ^ (n - 1) := by
    calc
      (A * (5 * r / R) ^ n) * (σ * R ^ (n - 1)) =
          (A * 5 ^ n * r / R) * (σ * r ^ (n - 1)) := by
        rw [div_pow, mul_pow, hrpow, hRpow]
        field_simp [hR.ne']
      _ = σ * r ^ (n - 1) := by
        change (R / R) * (σ * r ^ (n - 1)) = _
        rw [div_self hR.ne', one_mul]
  have hcritR : σ * R ^ (n - 1) ≤ μ.real (closedBall y R) :=
    le_of_mul_le_mul_left (hscale.trans_le hmass) (by positivity)
  apply densityRadius_le_of_critical hd₀.le
  refine ⟨hR, (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top μ _)).1 ?_⟩
  simpa [Measure.real, ENNReal.toReal_ofReal (show 0 ≤ σ * R ^ (n - 1) by positivity)]
    using hcritR

end YauGap.Sampling
