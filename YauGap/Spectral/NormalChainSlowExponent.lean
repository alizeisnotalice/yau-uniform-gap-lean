module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Max

@[expose] public section

open Filter Finset
open scoped Topology

namespace YauGap.Spectral

/-- An arbitrary fixed finite coefficient can be absorbed by choosing
the diverging integer exponent slowly enough. This keeps the exponent
at least two and does not require a rate on the original error. -/
theorem normal_chain_slow_exponent (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (C : ℕ → ℝ) :
    ∃ p : ℕ → ℕ, (∀ i, 2 ≤ p i) ∧ Tendsto p atTop atTop ∧
      Tendsto (fun i => C (p i) * e i) atTop (𝓝 0) := by
  have hs (k : ℕ) : ∃ N : ℕ, ∀ i ≥ N, |C (k+2) * e i| < 1 / ((k : ℝ)+1) := by
    have hLim : Tendsto (fun i => C (k+2) * e i) atTop (𝓝 0) :=
      by simpa only [mul_zero] using tendsto_const_nhds.mul he
    simpa only [Real.dist_eq, sub_zero] using
      (Metric.tendsto_atTop.mp hLim) _ (by positivity)
  choose N hN using hs
  let F (i : ℕ) := (range (i+1)).filter (fun k => N k ≤ i)
  let q (i : ℕ) := if h : (F i).Nonempty then (F i).max' h else 0
  have hFeas (k i : ℕ) (hk : k ≤ i) (hNi : N k ≤ i) : k ∈ F i :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), hNi⟩
  have hq : Tendsto q atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (max k (N k))] with i hi
    have hMem := hFeas k i ((le_max_left _ _).trans hi) ((le_max_right _ _).trans hi)
    have hNon : (F i).Nonempty := ⟨k,hMem⟩
    simp only [q, dite_eq_left hNon]
    exact le_max' _ _ hMem
  let p (i : ℕ) := q i + 2
  refine ⟨p, fun i => by dsimp [p]; omega, ?_, ?_⟩
  · exact tendsto_atTop_mono' _ (Eventually.of_forall fun i =>
      show q i ≤ p i from Nat.le_add_right _ _) hq
  · have hEventually : ∀ᶠ i in atTop, |C (p i) * e i| ≤ 1 / ((q i : ℝ)+1) := by
      filter_upwards [eventually_ge_atTop (N 0)] with i hi
      have hNon : (F i).Nonempty := ⟨0, hFeas 0 i (Nat.zero_le _) hi⟩
      have hMax : q i ∈ F i := by
        simp only [q, dite_eq_left hNon]
        exact max'_mem _ _
      exact (hN (q i) i (mem_filter.mp hMax).2).le
    have hReal : Tendsto (fun i => (q i : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hq)
    have hUpper : Tendsto (fun i => (1 : ℝ) / ((q i : ℝ) +1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hReal
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨N, hNε⟩ := Metric.tendsto_atTop.mp hUpper ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.mp hEventually
    refine ⟨max N M, fun i hi => ?_⟩
    have hPos : 0 ≤ (1 : ℝ) / ((q i : ℝ) + 1) := by positivity
    have hεi := hNε i ((le_max_left _ _).trans hi)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hPos] at hεi
    rw [Real.dist_eq, sub_zero]
    exact (hM i ((le_max_right _ _).trans hi)).trans_lt hεi

end YauGap.Spectral
