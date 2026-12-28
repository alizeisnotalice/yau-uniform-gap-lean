module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace YauGap.Sampling

open Filter Set
open scoped ContDiff Topology

/-- A smooth one-sided approximation to the indicator of a half-open
radial interval. The left transition is outside the interval, and the
right transition is inside it. -/
noncomputable def volumeRadialCutoff (a b : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  let δ := a / (2 * ((j : ℝ) + 1))
  Real.smoothTransition ((t - a) / δ + 1) * Real.smoothTransition ((b - t) / δ)

theorem contDiff_volumeRadialCutoff (a b : ℝ) (j : ℕ) : ContDiff ℝ ∞ (volumeRadialCutoff a b j) := by
  unfold volumeRadialCutoff
  dsimp only
  apply ContDiff.mul
  · exact Real.smoothTransition.contDiff.comp
      (((contDiff_id.sub contDiff_const).div_const _).add contDiff_const)
  · exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

theorem volumeRadialCutoff_bounds (a b : ℝ) (j : ℕ) (t : ℝ) :
    0 ≤ volumeRadialCutoff a b j t ∧ volumeRadialCutoff a b j t ≤ 1 := by
  unfold volumeRadialCutoff
  dsimp only
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _)⟩

theorem volumeRadialCutoff_eq_zero {a b : ℝ} (ha : 0 < a) (j : ℕ) {t : ℝ}
    (h : t ≤ a / 2 ∨ b ≤ t) : volumeRadialCutoff a b j t = 0 := by
  let δ := a / (2 * ((j : ℝ) + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ a / 2 := by
    apply (div_le_iff₀ (show 0 < 2 * ((j : ℝ) + 1) by positivity)).2
    nlinarith [show 0 ≤ a * (j : ℝ) by positivity]
  change Real.smoothTransition ((t - a) / δ + 1) * Real.smoothTransition ((b - t) / δ) = 0
  rcases h with h | h
  · have hz : (t - a) / δ + 1 ≤ 0 := by
      have hz' : (t - a) / δ ≤ -1 := (div_le_iff₀ hδ).2 (by linarith)
      linarith
    rw [Real.smoothTransition.zero_of_nonpos hz, zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hδ.le),
      mul_zero]

/-- The cutoff eventually equals the characteristic value at each radius,
including both endpoints. -/
theorem volumeRadialCutoff_eventually (a b : ℝ) (ha : 0 < a) (t : ℝ) :
    (fun j => volumeRadialCutoff a b j t) =ᶠ[atTop] fun _ => (Ico a b).indicator (fun _ => (1 : ℝ)) t := by
  let δ (j : ℕ) := a / (2 * ((j : ℝ) + 1))
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have he : δ = fun j : ℕ => (a / 2) * (1 / ((j : ℝ) + 1)) := by
      funext j
      dsimp [δ]
      field_simp [show ((j : ℝ) + 1) ≠ 0 by positivity]
    rw [he]
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (a / 2)
  by_cases htb : b ≤ t
  · exact Eventually.of_forall (fun j => by
      change volumeRadialCutoff a b j t = (Ico a b).indicator (fun _ => (1 : ℝ)) t
      have h_not : t ∉ Ico a b := fun ht => not_lt_of_ge htb ht.2
      rw [volumeRadialCutoff_eq_zero ha j (Or.inr htb), indicator_of_notMem h_not])
  · have ht_b : t < b := lt_of_not_ge htb
    by_cases hat : a ≤ t
    · filter_upwards [hδ_lim.eventually_lt_const (sub_pos.mpr ht_b)] with j hj
      change volumeRadialCutoff a b j t = (Ico a b).indicator (fun _ => (1 : ℝ)) t
      rw [indicator_of_mem (show t ∈ Ico a b from ⟨hat, ht_b⟩)]
      change Real.smoothTransition ((t - a) / δ j + 1) * Real.smoothTransition ((b - t) / δ j) = 1
      rw [Real.smoothTransition.one_of_one_le (le_add_of_nonneg_left (div_nonneg (sub_nonneg.mpr hat) (hδ j).le)),
        Real.smoothTransition.one_of_one_le ((le_div_iff₀ (hδ j)).2 (by simpa only [one_mul] using hj.le)),
        one_mul]
    · have ht_a : t < a := lt_of_not_ge hat
      filter_upwards [hδ_lim.eventually_lt_const (sub_pos.mpr ht_a)] with j hj
      change volumeRadialCutoff a b j t = (Ico a b).indicator (fun _ => (1 : ℝ)) t
      rw [indicator_of_notMem (fun ht : t ∈ Ico a b => hat ht.1)]
      change Real.smoothTransition ((t - a) / δ j + 1) * Real.smoothTransition ((b - t) / δ j) = 0
      have h0 : (t - a) / δ j + 1 ≤ 0 := by
        have h : (t - a) / δ j ≤ -1 := (div_le_iff₀ (hδ j)).2 (by linarith)
        linarith
      rw [Real.smoothTransition.zero_of_nonpos h0, zero_mul]

/-- The integrating factor for the radial distributional inequality in
squared chord distance. -/
noncomputable def volumeRadialWeight (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp ((n : ℝ) * t / 4) * t ^ (-(n : ℝ) / 2)

theorem volumeRadialWeight_pos (n : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < volumeRadialWeight n t := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht _)

theorem contDiffAt_volumeRadialWeight (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ ∞ (volumeRadialWeight n) t := by
  apply ContDiffAt.mul
  · exact Real.contDiff_exp.contDiffAt.comp t
      ((contDiff_const.mul contDiff_id).div_const (4 : ℝ)).contDiffAt
  · exact Real.contDiffAt_rpow_const_of_ne ht.ne'

theorem hasDerivAt_volumeRadialWeight (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (volumeRadialWeight n)
      (((n : ℝ) / 4 - (n : ℝ) / (2 * t)) * volumeRadialWeight n t) t := by
  have h_lin : HasDerivAt (fun u : ℝ => (n : ℝ) * u / 4) ((n : ℝ) / 4) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (n : ℝ)).div_const 4
  have h_exp : HasDerivAt (fun u : ℝ => Real.exp ((n : ℝ) * u / 4))
      (Real.exp ((n : ℝ) * t / 4) * ((n : ℝ) / 4)) t :=
    (Real.hasDerivAt_exp _).comp t h_lin
  have h_pow := Real.hasDerivAt_rpow_const (p := -(n : ℝ) / 2) (Or.inl ht.ne')
  have h_prod := h_exp.fun_mul h_pow
  change HasDerivAt (volumeRadialWeight n) _ t at h_prod
  convert h_prod using 1
  simp only [volumeRadialWeight, Real.rpow_sub_one ht.ne']
  field_simp [ht.ne']
  <;> ring

end YauGap.Sampling
