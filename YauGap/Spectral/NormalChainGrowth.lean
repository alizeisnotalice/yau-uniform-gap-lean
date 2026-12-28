module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set
open scoped Interval ENNReal

namespace YauGap.Spectral

/-- The actual radius integral in the finite normal chain has neither a
logarithmic singularity at (q=n-1) nor an exceptional integer index. -/
theorem normal_chain_radial_integral (n q : ℕ) (hq : q < n) {t R : ℝ}
    (ht : 0 < t) (htR : t ≤ R) :
    (∫ z in t..R, z ^ ((q : ℝ) + 1 / 2 - (n : ℝ))) =
      (R ^ ((q : ℝ) + 3 / 2 - (n : ℝ)) -
        t ^ ((q : ℝ) + 3 / 2 - (n : ℝ))) / ((q : ℝ) + 3 / 2 - (n : ℝ)) := by
  have hs : (q : ℝ) + 1 / 2 - (n : ℝ) ≠ -1 := by
    intro he
    by_cases h : q + 1 = n
    · have hc : (q : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h
      linarith
    · have h' : q + 2 ≤ n := by omega
      have hc : (q : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast h'
      linarith
  have h0 : (0 : ℝ) ∉ uIcc t R := by
    rw [uIcc_of_le htR]
    exact fun hz => ht.not_ge hz.1
  rw [integral_rpow (Or.inr ⟨hs, h0⟩),
    show (q : ℝ) + 1 / 2 - (n : ℝ) + 1 = (q : ℝ) + 3 / 2 - (n : ℝ) by ring]

/-- The radial budget gains a full power of the radius at every stage, with
one constant through the endpoint (q=n-1). -/
theorem normal_chain_radius_gain (n q : ℕ) (hq : q < n) {t R : ℝ}
    (ht : 0 < t) (htR : t ≤ R) (hR : R ≤ 1) :
    t^n * (1 + ∫ z in t..R, z ^ ((q : ℝ) + 1 / 2 - (n : ℝ))) ≤
      3 * t^(q + 1) := by
  let a : ℝ := (q : ℝ) + 1 - (n : ℝ)
  let b : ℝ := -(1 / 2)
  let c : ℝ := (q : ℝ) + 1 / 2 - (n : ℝ)
  have hc : c = a + b := by dsimp [a, b, c]; ring
  have ha : a ≤ 0 := by
    have h : q + 1 ≤ n := by omega
    have h' : (q : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h
    dsimp [a]
    linarith
  have hR₀ : 0 < R := ht.trans_le htR
  have h0 : (0 : ℝ) ∉ uIcc t R := by
    rw [uIcc_of_le htR]
    exact fun hz => ht.not_ge hz.1
  have hcInt : IntervalIntegrable (fun z : ℝ => z ^ c) volume t R :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h0)
  have hbInt : IntervalIntegrable (fun z : ℝ => z ^ b) volume t R :=
    intervalIntegral.intervalIntegrable_rpow' (by dsimp [b]; norm_num)
  have hmono : (∫ z in t..R, z ^ c) ≤ t ^ a * ∫ z in t..R, z ^ b := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on htR hcInt (hbInt.const_mul _) ?_
    intro z hz
    have hz₀ := ht.trans_le hz.1
    rw [hc, Real.rpow_add hz₀]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos ht hz.1 ha)
      (Real.rpow_nonneg hz₀.le _)
  have hbIntBound : (∫ z in t..R, z ^ b) ≤ 2 := by
    rw [integral_rpow (Or.inl (by dsimp [b]; norm_num)), show b + 1 = 1 / 2 by dsimp [b]; norm_num]
    have hRpow : R ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hR₀.le hR (by norm_num)
    have htpow : 0 ≤ t ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht.le _
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have ha1 : 1 ≤ t ^ a := by
    rw [← Real.one_rpow a]
    exact Real.rpow_le_rpow_of_nonpos ht (htR.trans hR) ha
  have hcc : (∫ z in t..R, z ^ c) ≤ t ^ a * 2 :=
    hmono.trans (mul_le_mul_of_nonneg_left hbIntBound (Real.rpow_nonneg ht.le _))
  change t^n * (1 + ∫ z in t..R, z ^ c) ≤ _
  calc
    _ ≤ t^n * (3 * t ^ a) := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg ht.le _)
    _ = 3 * (t ^ a * t^n) := by ring
    _ = _ := by
      rw [← Real.rpow_natCast t n, ← Real.rpow_add ht,
        show a + (n : ℝ) = ((q + 1 : ℕ) : ℝ) by dsimp [a]; push_cast; ring, Real.rpow_natCast]

/-- The window after (q) steps, with (J=n+4) and the last initial
index (J-1). -/
def normalChainWindow (n q : ℕ) : Set ℤ :=
  Icc (-((n : ℤ) + 4) + (q : ℤ)) ((n : ℤ) + 3 - (q : ℤ))

theorem normal_chain_window_neighbors (n q : ℕ) (j : ℤ) :
    j ∈ normalChainWindow n (q + 1) ↔
      j - 1 ∈ normalChainWindow n q ∧ j + 1 ∈ normalChainWindow n q := by
  simp only [normalChainWindow, mem_Icc, Nat.cast_succ]
  omega

theorem normal_chain_terminal_window (n : ℕ) : normalChainWindow n n = Icc (-4 : ℤ) 3 := by
  simp only [normalChainWindow]
  congr 1 <;> omega

theorem normal_chain_central_in_terminal (n : ℕ) : Icc (-2 : ℤ) 2 ⊆ normalChainWindow n n := by
  rw [normal_chain_terminal_window]
  exact Icc_subset_Icc (by norm_num) (by norm_num)

/-- Uniform power growth at all centers and radii on one chain window.
For the geometric application (F(j,x,t)) is the real mass of the
limiting bulk energy measure on (B_t(x)). -/
def ChainPowerGrowth {X : Type*} (F : ℤ → X → ℝ → ℝ) (n q : ℕ) (R : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ j ∈ normalChainWindow n q, ∀ x t, 0 < t → t ≤ R →
    F j x t ≤ K * t^q

/-- Induction over the actual consecutive windows. The geometric input is
the radial integral estimate at indices whose two neighbors lie in the
prior window. No improved power estimate is supplied as a premise. -/
theorem normal_chain_growth_iteration {X : Type*} (F : ℤ → X → ℝ → ℝ)
    (n : ℕ) (R : ℝ) (hR : R ≤ 1) (hBase : ChainPowerGrowth F n 0 R)
    (hStep : ∀ q < n, ChainPowerGrowth F n q R →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j, j - 1 ∈ normalChainWindow n q → j + 1 ∈ normalChainWindow n q →
        ∀ x t, 0 < t → t ≤ R →
          F j x t ≤ C * (t^n * (1 + ∫ z in t..R, z ^ ((q : ℝ) + 1 / 2 - (n : ℝ))))) :
    ∀ q ≤ n, ChainPowerGrowth F n q R := by
  intro q hq
  induction q with
  | zero => exact hBase
  | succ q ih =>
      have hq' : q < n := by omega
      obtain ⟨C, hC, hStepC⟩ := hStep q hq' (ih (by omega))
      refine ⟨3 * C, by positivity, ?_⟩
      intro j hj x t ht htR
      obtain ⟨hj₁, hj₂⟩ := (normal_chain_window_neighbors n q j).mp hj
      calc
        _ ≤ C * (t^n * (1 + ∫ z in t..R, z ^ ((q : ℝ) + 1 / 2 - (n : ℝ)))) :=
          hStepC j hj₁ hj₂ x t ht htR
        _ ≤ C * (3 * t^(q + 1)) :=
          mul_le_mul_of_nonneg_left (normal_chain_radius_gain n q hq' ht htR hR) hC
        _ = _ := by ring

end YauGap.Spectral
