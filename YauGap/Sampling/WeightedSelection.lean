module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

namespace YauGap.Sampling

open Filter Finset
open scoped BigOperators Topology

/-- Keep the longest admissible prefix among the first `i + 1` lengths. For each
fixed length, all sufficiently late rows admit that prefix. -/
theorem exists_slow_prefix {E : ℕ → ℕ → ℝ} {budget : ℕ → ℝ}
    (hE : ∀ k, ∀ᶠ i in atTop, E i k ≤ budget k) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
      ∀ i, ∀ k ∈ range (N i), E i k ≤ budget k := by
  classical
  let candidates (i : ℕ) := (range (i + 1)).filter (fun n =>
    ∀ k ∈ range n, E i k ≤ budget k)
  have hnonempty (i : ℕ) : (candidates i).Nonempty := by
    refine ⟨0, ?_⟩
    simp [candidates]
  let N (i : ℕ) := (candidates i).max' (hnonempty i)
  refine ⟨N, tendsto_atTop.2 ?_, ?_⟩
  · intro n
    have hprefix : ∀ᶠ i in atTop, ∀ k ∈ range n, E i k ≤ budget k := by
      exact (eventually_all_finset (range n)).2 (fun k _ => hE k)
    filter_upwards [hprefix, eventually_ge_atTop n] with i hi hin
    have hmem : n ∈ candidates i :=
      mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hin), hi⟩
    exact (candidates i).le_max' n hmem
  · intro i
    have hmem : N i ∈ candidates i := (candidates i).max'_mem (hnonempty i)
    exact (mem_filter.1 hmem).2

/-- The fixed-scale bound can be a limsup estimate. The positive summable
slack below gives a uniform budget for the slowly increasing prefixes. -/
theorem exists_slow_prefix_sum {E : ℕ → ℕ → ℝ} {majorant : ℕ → ℝ}
    (hmajorant : Summable majorant) (hnonneg : ∀ k, 0 ≤ majorant k)
    (hE : ∀ k, ∀ᶠ i in atTop, E i k ≤ majorant k) :
    ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
      ∀ i, ∑ k ∈ range (N i), E i k ≤ ∑' k, majorant k := by
  obtain ⟨N, hN, hprefix⟩ := exists_slow_prefix hE
  refine ⟨N, hN, fun i => ?_⟩
  exact (sum_le_sum (hprefix i)).trans
    (hmajorant.sum_le_tsum (range (N i)) (fun k _ => hnonneg k))

/-- Pass the fixed-rotation mismatch bound to the exceptional masses before
choosing a countable sequence of rotation fractions. -/
theorem limsup_exception_le_of_mismatch {E mismatch : ℕ → ℝ} {p C : ℝ}
    (hp : 0 < p) (hE : ∀ᶠ i in atTop, 0 ≤ E i)
    (hpoint : ∀ᶠ i in atTop, E i * p ≤ mismatch i)
    (hbounded : IsBoundedUnder (· ≤ ·) atTop mismatch)
    (hlim : limsup mismatch atTop ≤ C) :
    limsup E atTop ≤ C / p := by
  obtain ⟨B, hB⟩ := hbounded.eventually_le
  have hEbounded : IsBoundedUnder (· ≤ ·) atTop E := by
    refine ⟨B / p, eventually_map.2 ?_⟩
    filter_upwards [hpoint, hB] with i hi hiB
    exact (le_div_iff₀ hp).2 (hi.trans hiB)
  have hEcobounded : IsCoboundedUnder (· ≤ ·) atTop E :=
    IsCoboundedUnder.of_frequently_ge hE.frequently
  refine (limsup_le_iff hEcobounded hEbounded).2 (fun z hz => ?_)
  have hz' : C < z * p := (div_lt_iff₀ hp).1 hz
  have hlt := eventually_lt_of_limsup_lt (hlim.trans_lt hz') hbounded
  filter_upwards [hpoint, hlt] with i hi hiz
  exact ((le_div_iff₀ hp).2 hi).trans_lt ((div_lt_iff₀ hp).2 hiz)

/-- Choose strictly decreasing rotation fractions such that each fixed
fraction admits an eventual geometric error bound. The ambient sequence
limit is taken with the chosen fraction held fixed. -/
theorem exists_rotation_fractions (exception : ℕ → ℝ → ℕ → ℝ)
    (hosc : ∀ k, ∃ C b₀ : ℝ, 0 ≤ C ∧ 0 < b₀ ∧ ∀ b, 0 < b → b ≤ b₀ →
      IsBoundedUnder (· ≤ ·) atTop (exception k b) ∧
        limsup (exception k b) atTop ≤ C * b) :
    ∃ b : ℕ → ℝ, StrictAnti b ∧ Tendsto b atTop (𝓝 0) ∧
      (∀ k, 0 < b k) ∧
      ∀ k, ∀ᶠ i in atTop, exception k (b k) i ≤ (1 / 2 : ℝ) ^ k := by
  classical
  choose C b₀ hk using hosc
  let cap (k : ℕ) := min (b₀ k) ((1 / 2 : ℝ) ^ k / (2 * (C k + 1)))
  have hcap (k : ℕ) : 0 < cap k := by
    have hC := (hk k).1
    exact lt_min (hk k).2.1 (by positivity)
  let b : ℕ → ℝ := Nat.rec (cap 0) (fun k prev => min (cap (k + 1)) (prev / 2))
  have hpos (k : ℕ) : 0 < b k := by
    induction k with
    | zero => exact hcap 0
    | succ k ih => exact lt_min (hcap (k + 1)) (by positivity)
  have hle (k : ℕ) : b k ≤ cap k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact min_le_left _ _
  have hstep (k : ℕ) : b (k + 1) ≤ b k / 2 := min_le_right _ _
  have hpow (k : ℕ) : b k ≤ b 0 * (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        b (k + 1) ≤ b k / 2 := hstep k
        _ ≤ (b 0 * (1 / 2 : ℝ) ^ k) / 2 := by gcongr
        _ = b 0 * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  refine ⟨b, strictAnti_nat_of_succ_lt (fun k => (hstep k).trans_lt (by linarith [hpos k])),
    squeeze_zero (fun k => (hpos k).le) hpow ?_, hpos, ?_⟩
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)).const_mul (b 0)
  · intro k
    have hC := (hk k).1
    obtain ⟨hbounded, hlim⟩ :=
      (hk k).2.2 (b k) (hpos k) ((hle k).trans (min_le_left _ _))
    have hCpos : 0 < C k + 1 := by positivity
    have hbudget : C k * b k ≤ (1 / 2 : ℝ) ^ k / 2 := by
      calc
        C k * b k ≤ C k * ((1 / 2 : ℝ) ^ k / (2 * (C k + 1))) :=
          mul_le_mul_of_nonneg_left ((hle k).trans (min_le_right _ _)) hC
        _ = C k / (C k + 1) * ((1 / 2 : ℝ) ^ k / 2) := by
          field_simp [hCpos.ne']
        _ ≤ (1 / 2 : ℝ) ^ k / 2 :=
          mul_le_of_le_one_left (by positivity) ((div_le_one hCpos).2 (by linarith))
    have hstrict : limsup (exception k (b k)) atTop < (1 / 2 : ℝ) ^ k := by
      have hposPow : 0 < (1 / 2 : ℝ) ^ k := by positivity
      exact (hlim.trans hbudget).trans_lt (by linarith)
    exact (eventually_lt_of_limsup_lt hstrict hbounded).mono (fun _ h => h.le)

/-- The weight multiplying the rescaled squared Hessian energy leaves
exactly the factor `σ r²` in dimension `n + 1`. -/
theorem weighted_hessian_scale (n : ℕ) (σ r localEnergy : ℝ) (hr : 0 < r) :
    (σ * r ^ ((n : ℤ) - 1)) * (r ^ (3 - (n : ℤ)) * localEnergy) =
      σ * r ^ (2 : ℕ) * localEnergy := by
  have hexp : (n : ℤ) - 1 + (3 - (n : ℤ)) = 2 := by ring
  calc
    (σ * r ^ ((n : ℤ) - 1)) * (r ^ (3 - (n : ℤ)) * localEnergy) =
        σ * (r ^ ((n : ℤ) - 1) * r ^ (3 - (n : ℤ))) * localEnergy := by ring
    _ = σ * r ^ (2 : ℕ) * localEnergy := by rw [← zpow_add₀ hr.ne', hexp, zpow_ofNat]

/-- Summing local Hessian energies with bounded overlap and multiplying by
their weights preserves vanishing of the global scaled energy. -/
theorem weighted_hessian_energy_le {α : Type*}
    (s : Finset α) (n : ℕ) (r localEnergy : α → ℝ)
    {σ R L globalEnergy : ℝ} (hσ : 0 ≤ σ) (hR : 0 ≤ R)
    (hr : ∀ x ∈ s, 0 < r x ∧ r x ≤ R)
    (hlocal : ∀ x ∈ s, 0 ≤ localEnergy x)
    (hoverlap : ∑ x ∈ s, localEnergy x ≤ L * globalEnergy) :
    ∑ x ∈ s, (σ * r x ^ ((n : ℤ) - 1)) *
        (r x ^ (3 - (n : ℤ)) * localEnergy x) ≤
      (R ^ 2 * L) * (σ * globalEnergy) := by
  calc
    ∑ x ∈ s, (σ * r x ^ ((n : ℤ) - 1)) *
        (r x ^ (3 - (n : ℤ)) * localEnergy x) =
          ∑ x ∈ s, σ * r x ^ (2 : ℕ) * localEnergy x :=
      sum_congr rfl (fun x hx => weighted_hessian_scale n σ (r x) (localEnergy x) (hr x hx).1)
    _ ≤ ∑ x ∈ s, σ * R ^ 2 * localEnergy x := by
      apply sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr x hx).1.le (hr x hx).2 2) hσ)
        (hlocal x hx)
    _ = σ * R ^ 2 * ∑ x ∈ s, localEnergy x := by rw [mul_sum]
    _ ≤ σ * R ^ 2 * (L * globalEnergy) :=
      mul_le_mul_of_nonneg_left hoverlap (mul_nonneg hσ (pow_nonneg hR 2))
    _ = (R ^ 2 * L) * (σ * globalEnergy) := by ring

/-- A finite covering with total covered mass at least `q` and total cost
at most `W` has a subfamily with definite weight and positive relative mass. -/
theorem weight_of_positive_relative_mass {α : Type*}
    (s : Finset α) (w mass : α → ℝ) {q W A : ℝ}
    (hq : 0 < q) (hW : 0 ≤ W) (hA : 0 ≤ A)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hcost : ∑ x ∈ s, w x ≤ W)
    (hcovered : q ≤ ∑ x ∈ s, mass x)
    (hmass : ∀ x ∈ s, mass x ≤ A * w x) :
    let t := q / (2 * (W + 1))
    let good := s.filter (fun x => t * w x ≤ mass x)
    q / (2 * (A + 1)) ≤ ∑ x ∈ good, w x := by
  classical
  dsimp only
  let t := q / (2 * (W + 1))
  let good := s.filter (fun x => t * w x ≤ mass x)
  let bad := s.filter (fun x => ¬ t * w x ≤ mass x)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have htW : t * W ≤ q / 2 := by
    dsimp [t]
    apply (le_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).2
    calc
      q / (2 * (W + 1)) * W * 2 ≤ q / (2 * (W + 1)) * (W + 1) * 2 := by
        gcongr
        linarith
      _ = q := by field_simp
  have hbadCost : ∑ x ∈ bad, w x ≤ W :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun x hx _ => hw x hx)).trans hcost
  have hbadMass : ∑ x ∈ bad, mass x ≤ q / 2 := by
    calc
      ∑ x ∈ bad, mass x ≤ ∑ x ∈ bad, t * w x :=
        sum_le_sum (fun x hx => le_of_lt (lt_of_not_ge (mem_filter.1 hx).2))
      _ = t * ∑ x ∈ bad, w x := by rw [mul_sum]
      _ ≤ t * W := mul_le_mul_of_nonneg_left hbadCost ht
      _ ≤ q / 2 := htW
  have hgoodMass : ∑ x ∈ good, mass x ≤ A * ∑ x ∈ good, w x := by
    rw [mul_sum]
    exact sum_le_sum (fun x hx => hmass x (mem_filter.1 hx).1)
  have hsplit : ∑ x ∈ good, mass x + ∑ x ∈ bad, mass x = ∑ x ∈ s, mass x :=
    sum_filter_add_sum_filter_not s (fun x => t * w x ≤ mass x) mass
  have hwgood : 0 ≤ ∑ x ∈ good, w x := sum_nonneg (fun x hx => hw x (mem_filter.1 hx).1)
  change q / (2 * (A + 1)) ≤ ∑ x ∈ good, w x
  apply (div_le_iff₀ (show 0 < 2 * (A + 1) by positivity)).2
  nlinarith

/-- A weighted upper-tail bound on a finite set. This form also covers a
zero cost budget, provided the threshold itself is positive. -/
theorem weight_filter_le_budget {α : Type*} (s : Finset α) (w c : α → ℝ)
    {threshold budget : ℝ} (hthreshold : 0 < threshold)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hc : ∀ x ∈ s, 0 ≤ c x)
    (hbudget : ∑ x ∈ s, w x * c x ≤ budget) :
    ∑ x ∈ s.filter (fun x => threshold < c x), w x ≤ budget / threshold := by
  classical
  let tail := s.filter (fun x => threshold < c x)
  change ∑ x ∈ tail, w x ≤ budget / threshold
  apply (le_div_iff₀ hthreshold).2
  calc
    (∑ x ∈ tail, w x) * threshold = ∑ x ∈ tail, w x * threshold := by
      rw [sum_mul]
    _ ≤ ∑ x ∈ tail, w x * c x :=
      sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (mem_filter.1 hx).2.le
        (hw x (mem_filter.1 hx).1))
    _ ≤ ∑ x ∈ s, w x * c x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun x hx _ => mul_nonneg (hw x hx) (hc x hx))
    _ ≤ budget := hbudget

/-- Two weighted Markov estimates select a single center in the same subfamily.
The energy slack permits a positive threshold even when the total energy is zero. -/
theorem exists_center_with_two_cost_bounds {α : Type*} (s : Finset α)
    (w exception energy : α → ℝ) {q B Δ δ : ℝ}
    (hq : 0 < q) (hB : 0 ≤ B) (hΔ : 0 ≤ Δ) (hδ : 0 < δ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (he : ∀ x ∈ s, 0 ≤ exception x)
    (henergy : ∀ x ∈ s, 0 ≤ energy x)
    (hs : q ≤ ∑ x ∈ s, w x) (hbad : ∑ x ∈ s, w x * exception x ≤ B)
    (heCost : ∑ x ∈ s, w x * energy x ≤ Δ) :
    ∃ x ∈ s, exception x ≤ 4 * (B + 1) / q ∧ energy x ≤ 4 * (Δ + δ) / q := by
  classical
  let t₁ := 4 * (B + 1) / q
  let t₂ := 4 * (Δ + δ) / q
  let bad₁ := s.filter (fun x => t₁ < exception x)
  let bad₂ := s.filter (fun x => t₂ < energy x)
  have ht₁ : 0 < t₁ := by dsimp [t₁]; positivity
  have ht₂ : 0 < t₂ := by dsimp [t₂]; positivity
  have h₁ : ∑ x ∈ bad₁, w x ≤ q / 4 := by
    refine (weight_filter_le_budget s w exception ht₁ hw he hbad).trans ?_
    apply (div_le_iff₀ ht₁).2
    dsimp [t₁]
    field_simp
    linarith
  have h₂ : ∑ x ∈ bad₂, w x ≤ q / 4 := by
    refine (weight_filter_le_budget s w energy ht₂ hw henergy heCost).trans ?_
    apply (div_le_iff₀ ht₂).2
    dsimp [t₂]
    field_simp
    linarith
  change ∃ x ∈ s, exception x ≤ t₁ ∧ energy x ≤ t₂
  by_contra! h
  have hsub : s ⊆ bad₁ ∪ bad₂ := by
    intro x hx
    by_cases hex : exception x ≤ t₁
    · exact mem_union_right _ (mem_filter.2 ⟨hx, h x hx hex⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨hx, lt_of_not_ge hex⟩)
  have hsle : ∑ x ∈ s, w x ≤ (∑ x ∈ bad₁, w x) + ∑ x ∈ bad₂, w x := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => ?_)).trans ?_
    · rcases mem_union.1 hx with hx | hx
      · exact hw x (mem_filter.1 hx).1
      · exact hw x (mem_filter.1 hx).1
    · rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg (fun x hx =>
        hw x (mem_filter.1 (mem_inter.1 hx).1).1))
  linarith


/-- Section 6.4, from finite covering data and overlap estimates to one
sequence of centers. The local exceptional masses are unnormalized; the
factor `1 / w` is introduced only when testing candidate centers. -/
theorem exists_selected_centers {α : ℕ → Type*}
    (s : ∀ i, Finset (α i))
    (w mass energy : ∀ i, α i → ℝ)
    (globalException : ℕ → ℕ → ℝ) (localException : ∀ i, α i → ℕ → ℝ)
    (majorant : ℕ → ℝ) {q W A L : ℝ}
    (hq : 0 < q) (hW : 0 ≤ W) (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hw : ∀ i x, x ∈ s i → 0 < w i x)
    (he : ∀ i x, x ∈ s i → 0 ≤ energy i x)
    (hloc : ∀ i x k, x ∈ s i → 0 ≤ localException i x k)
    (hcost : ∀ᶠ i in atTop, ∑ x ∈ s i, w i x ≤ W)
    (hcovered : ∀ᶠ i in atTop, q ≤ ∑ x ∈ s i, mass i x)
    (hmass : ∀ᶠ i in atTop, ∀ x ∈ s i, mass i x ≤ A * w i x)
    (hoverlap : ∀ i k, ∑ x ∈ s i, localException i x k ≤ L * globalException i k)
    (hmajorant : Summable majorant) (hmaj : ∀ k, 0 ≤ majorant k)
    (hglobal : ∀ k, ∀ᶠ i in atTop, globalException i k ≤ majorant k)
    (henergy : Tendsto (fun i => ∑ x ∈ s i, w i x * energy i x) atTop (𝓝 0)) :
    ∃ (N : ℕ → ℕ) (I : ℕ) (x : ∀ j, α (j + I)) (c B : ℝ),
      Tendsto N atTop atTop ∧ 0 < c ∧
      (∀ j, x j ∈ s (j + I) ∧ c * w (j + I) (x j) ≤ mass (j + I) (x j) ∧
        (∑ k ∈ range (N (j + I)), localException (j + I) (x j) k) /
          w (j + I) (x j) ≤ B) ∧
      Tendsto (fun j => energy (j + I) (x j)) atTop (𝓝 0) := by
  classical
  obtain ⟨N, hN, hprefix⟩ := exists_slow_prefix_sum hmajorant hmaj hglobal
  let c := q / (2 * (W + 1))
  let q' := q / (2 * (A + 1))
  let B := L * ∑' k, majorant k
  let good (i : ℕ) := (s i).filter (fun x => c * w i x ≤ mass i x)
  let exc (i : ℕ) (x : α i) :=
    (∑ k ∈ range (N i), localException i x k) / w i x
  let Δ (i : ℕ) := ∑ x ∈ s i, w i x * energy i x
  let δ (i : ℕ) := 1 / ((i : ℝ) + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hq' : 0 < q' := by dsimp [q']; positivity
  have hB : 0 ≤ B := mul_nonneg hL (tsum_nonneg hmaj)
  have hΔ (i : ℕ) : 0 ≤ Δ i :=
    sum_nonneg (fun x hx => mul_nonneg (hw i x hx).le (he i x hx))
  have hδ (i : ℕ) : 0 < δ i := by dsimp [δ]; positivity
  have hexc (i : ℕ) (x : α i) (hx : x ∈ s i) : 0 ≤ exc i x :=
    div_nonneg (sum_nonneg (fun k _ => hloc i x k hx)) (hw i x hx).le
  have hweighted (i : ℕ) : ∑ x ∈ s i, w i x * exc i x ≤ B := by
    calc
      ∑ x ∈ s i, w i x * exc i x =
          ∑ x ∈ s i, ∑ k ∈ range (N i), localException i x k := by
        apply sum_congr rfl
        intro x hx
        dsimp [exc]
        field_simp [(hw i x hx).ne']
      _ = ∑ k ∈ range (N i), ∑ x ∈ s i, localException i x k := sum_comm
      _ ≤ ∑ k ∈ range (N i), L * globalException i k :=
        sum_le_sum (fun k _ => hoverlap i k)
      _ = L * ∑ k ∈ range (N i), globalException i k := by rw [mul_sum]
      _ ≤ B := mul_le_mul_of_nonneg_left (hprefix i) hL
  have hchoose : ∀ᶠ i in atTop, ∃ x ∈ good i,
      exc i x ≤ 4 * (B + 1) / q' ∧ energy i x ≤ 4 * (Δ i + δ i) / q' := by
    filter_upwards [hcost, hcovered, hmass] with i hiCost hiCovered hiMass
    have hgood : q' ≤ ∑ x ∈ good i, w i x :=
      weight_of_positive_relative_mass (s i) (w i) (mass i) hq hW hA
        (fun x hx => (hw i x hx).le) hiCost hiCovered hiMass
    have hsub : good i ⊆ s i := filter_subset _ _
    exact exists_center_with_two_cost_bounds (good i) (w i) (exc i) (energy i)
      hq' hB (hΔ i) (hδ i) (fun x hx => (hw i x (hsub hx)).le)
      (fun x hx => hexc i x (hsub hx)) (fun x hx => he i x (hsub hx)) hgood
      ((sum_le_sum_of_subset_of_nonneg hsub
        (fun x hx _ => mul_nonneg (hw i x hx).le (hexc i x hx))).trans (hweighted i))
      (sum_le_sum_of_subset_of_nonneg hsub
        (fun x hx _ => mul_nonneg (hw i x hx).le (he i x hx)))
  obtain ⟨I, hI⟩ := eventually_atTop.1 hchoose
  have htail (j : ℕ) := hI (j + I) (Nat.le_add_left I j)
  choose x hx hbad hen using htail
  refine ⟨N, I, x, c, 4 * (B + 1) / q', hN, hc, ?_, ?_⟩
  · intro j
    have hmem := mem_filter.1 (hx j)
    exact ⟨hmem.1, hmem.2, hbad j⟩
  · have hrate : Tendsto (fun i => 4 * (Δ i + δ i) / q') atTop (𝓝 0) := by
      have hδ₀ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds.mul (henergy.add hδ₀)).div_const q'
    exact squeeze_zero (fun j => he (j + I) (x j) (mem_filter.1 (hx j)).1)
      hen (hrate.comp (tendsto_add_atTop_nat I))

end YauGap.Sampling
