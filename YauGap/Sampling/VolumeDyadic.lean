module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace YauGap.Sampling

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

/-- A decreasing dyadic radius list parameterized by its largest radius. -/
noncomputable def volumeDyadicRadius (R : ℝ) (j : ℕ) : ℝ :=
  R / (2 : ℝ) ^ j

theorem volumeDyadicRadius_eq_mul_of_le (R : ℝ) {i j : ℕ} (hij : i ≤ j) :
    volumeDyadicRadius R i = volumeDyadicRadius R j * (2 : ℝ) ^ (j - i) := by
  have hd : i + (j - i) = j := by omega
  have hp : (2 : ℝ) ^ j = (2 : ℝ) ^ i * (2 : ℝ) ^ (j - i) := by
    rw [← pow_add, hd]
  dsimp [volumeDyadicRadius]
  rw [hp]
  field_simp

/-- A multiplicative window of factor at most `2^L` contains at most
`L + 1` dyadic scales. The bound concerns indices, not distinct values
of the density radius field. -/
theorem card_volumeDyadic_in_window_le (s : Finset ℕ) (R : ℝ)
    {lo hi : ℝ} {L : ℕ} (hlo : 0 < lo) (hsize : hi ≤ (2 : ℝ) ^ L * lo)
    (hwindow : ∀ j ∈ s, lo ≤ volumeDyadicRadius R j ∧ volumeDyadicRadius R j ≤ hi) :
    s.card ≤ L + 1 := by
  classical
  by_cases hne : s.Nonempty
  · let i := s.min' hne
    have hi₀ : i ∈ s := s.min'_mem hne
    have hsub : s ⊆ Finset.Icc i (i + L) := by
      intro j hj
      have hij : i ≤ j := s.min'_le j hj
      have hpow : lo * (2 : ℝ) ^ (j - i) ≤ lo * (2 : ℝ) ^ L := by
        calc
          lo * (2 : ℝ) ^ (j - i) ≤ volumeDyadicRadius R j * (2 : ℝ) ^ (j - i) :=
            mul_le_mul_of_nonneg_right (hwindow j hj).1 (by positivity)
          _ = volumeDyadicRadius R i := (volumeDyadicRadius_eq_mul_of_le R hij).symm
          _ ≤ hi := (hwindow i hi₀).2
          _ ≤ lo * (2 : ℝ) ^ L := by rw [mul_comm lo]; exact hsize
      have hΔ : j - i ≤ L := by
        by_contra! hlt
        exact (not_lt_of_ge (le_of_mul_le_mul_left hpow hlo))
          (pow_lt_pow_right₀ (show (1 : ℝ) < 2 by norm_num) hlt)
      exact Finset.mem_Icc.2 ⟨hij, by omega⟩
    exact (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  · simp [not_nonempty_iff_eq_empty.1 hne]

/-- The windows in the weighted volume proof have an overlap bound linear
in the shell index. The fixed exponent `M` absorbs the fixed comparison
constants, including the chord-radius comparison factor. -/
theorem card_volumeDyadic_density_window_le (s : Finset ℕ) {R ρ C D : ℝ}
    (k p M : ℕ) (hR : 0 < R) (hC : 0 < C) (hD : 0 < D)
    (hsize : C * D ≤ (2 : ℝ) ^ M)
    (hwindow : ∀ j ∈ s,
      volumeDyadicRadius R j / (C * ((2 : ℝ) ^ (k + 1)) ^ p) ≤ ρ ∧
        ρ ≤ D * volumeDyadicRadius R j) :
    s.card ≤ M + (k + 1) * p + 1 := by
  classical
  by_cases hne : s.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hne
    have hpos : 0 < ρ := (show 0 < volumeDyadicRadius R j₀ / (C * ((2 : ℝ) ^ (k + 1)) ^ p)
      by dsimp [volumeDyadicRadius]; positivity).trans_le (hwindow j₀ hj₀).1
    let T := ((2 : ℝ) ^ (k + 1)) ^ p
    have hT : 0 < T := by dsimp [T]; positivity
    have hCT : 0 < C * T := mul_pos hC hT
    refine card_volumeDyadic_in_window_le s R (lo := ρ / D) (hi := (C * T) * ρ)
      (by positivity) ?_ ?_
    · have hpow : (2 : ℝ) ^ (M + (k + 1) * p) = (2 : ℝ) ^ M * T := by
        rw [pow_add, pow_mul]
      rw [hpow, show (2 : ℝ) ^ M * T * (ρ / D) = ((2 : ℝ) ^ M * T * ρ) / D by ring]
      apply (le_div_iff₀ hD).2
      calc
        ((C * T) * ρ) * D = (C * D) * (T * ρ) := by ring
        _ ≤ (2 : ℝ) ^ M * (T * ρ) :=
          mul_le_mul_of_nonneg_right hsize (mul_nonneg hT.le hpos.le)
        _ = (2 : ℝ) ^ M * T * ρ := by ring
    · intro j hj
      exact ⟨(div_le_iff₀ hD).2 (by simpa [mul_comm] using (hwindow j hj).2),
        by simpa [T, mul_comm] using (div_le_iff₀ hCT).1 (hwindow j hj).1⟩
  · simp [not_nonempty_iff_eq_empty.1 hne]

/-- Countable bounded overlap controls the sum of restricted nonnegative
integrals. A cardinality bound on every finite subfamily is sufficient. -/
theorem tsum_setLIntegral_le_of_card_overlap {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (W : ℕ → Set X) (g : X → ℝ≥0∞) (hW : ∀ j, MeasurableSet (W j))
    (hg : Measurable g) (L : ℕ)
    (hcount : ∀ x (s : Finset ℕ), (s.filter (fun j => x ∈ W j)).card ≤ L) :
    (∑' j, ∫⁻ x in W j, g x ∂μ) ≤ (L : ℝ≥0∞) * (∫⁻ x, g x ∂μ) := by
  classical
  have hpoint (x : X) : (∑' j, (W j).indicator g x) ≤ (L : ℝ≥0∞) * g x := by
    rw [tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    calc
      ∑ j ∈ s, (W j).indicator g x = ∑ j ∈ s.filter (fun j => x ∈ W j), g x := by
        rw [Finset.sum_filter]
        rfl
      _ = ((s.filter (fun j => x ∈ W j)).card : ℝ≥0∞) * g x := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ≥0∞) * g x := by
        gcongr
        exact hcount x s
  simp_rw [← lintegral_indicator (hW _)]
  rw [← lintegral_tsum (fun j => (hg.indicator (hW j)).aemeasurable),
    ← lintegral_const_mul _ hg]
  exact lintegral_mono hpoint

/-- The shell factor is summable even after the density-window overlap
bound grows linearly in the shell index. -/
theorem volumeShell_weighted_overlap_tsum_ne_top (M p : ℕ) :
    (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k * ((M + (k + 1) * p + 1 : ℕ) : ℝ≥0∞)) ≠ ∞ := by
  let f (k : ℕ) := (1 / 2 : ℝ) ^ k * ((M + (k + 1) * p + 1 : ℕ) : ℝ)
  have hgeo := summable_geometric_two
  have hlin : Summable (fun k : ℕ => (k : ℝ) * (1 / 2 : ℝ) ^ k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (r := (1 / 2 : ℝ)) (by norm_num)
  have hsum : Summable f := by
    convert (hgeo.mul_left (M + p + 1 : ℝ)).add (hlin.mul_left (p : ℝ)) using 1
    funext k
    dsimp [f]
    push_cast
    ring
  have heq : (fun k : ℕ => (1 / 2 : ℝ≥0∞) ^ k * ((M + (k + 1) * p + 1 : ℕ) : ℝ≥0∞)) =
      fun k => ENNReal.ofReal (f k) := by
    funext k
    dsimp [f]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_natCast]
    norm_num [ENNReal.ofReal_div_of_pos]
  rw [heq]
  exact hsum.tsum_ofReal_ne_top

/-- The squared dyadic radii have a finite geometric sum. This is the
summation used for the heat Dirichlet error. -/
theorem volumeDyadic_squared_tsum_ne_top (R : ℝ) :
    (∑' j : ℕ, ENNReal.ofReal (volumeDyadicRadius R j ^ 2)) ≠ ∞ := by
  have hS : Summable (fun j : ℕ => volumeDyadicRadius R j ^ 2) := by
    convert (summable_geometric_of_norm_lt_one (x := (1 / 4 : ℝ)) (by norm_num)).mul_left
      (R ^ 2) using 1
    funext j
    dsimp [volumeDyadicRadius]
    rw [div_pow, one_div_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul]
    norm_num
    ring
  exact hS.tsum_ofReal_ne_top

end YauGap.Sampling
