module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Closed radii attaining the threshold in §4.1. -/
def criticalRadii (μ : Measure X) (n : ℕ) (σ : ℝ) (x : X) : Set ℝ :=
  {r | 0 < r ∧ ENNReal.ofReal (σ * r ^ (n - 1)) ≤ μ (closedBall x r)}

/-- The cap is included in the infimum set. This gives the capped radius
even if there are no radii attaining the mass threshold. -/
noncomputable def densityRadius (μ : Measure X) (n : ℕ) (σ d₀ : ℝ) (x : X) : ℝ :=
  sInf (insert d₀ (criticalRadii μ n σ x))

theorem densityRadius_candidates_bddBelow (μ : Measure X) (n : ℕ) (σ d₀ : ℝ)
    (x : X) (hd₀ : 0 ≤ d₀) : BddBelow (insert d₀ (criticalRadii μ n σ x)) := by
  refine ⟨0, ?_⟩
  intro r hr
  rcases mem_insert_iff.1 hr with rfl | hr
  · exact hd₀
  · exact hr.1.le

theorem densityRadius_le_cap (μ : Measure X) (n : ℕ) (σ d₀ : ℝ) (x : X) (hd₀ : 0 ≤ d₀) :
    densityRadius μ n σ d₀ x ≤ d₀ :=
  csInf_le (densityRadius_candidates_bddBelow μ n σ d₀ x hd₀) (mem_insert_self _ _)

theorem densityRadius_nonneg (μ : Measure X) (n : ℕ) (σ d₀ : ℝ) (x : X) (hd₀ : 0 ≤ d₀) :
    0 ≤ densityRadius μ n σ d₀ x := by
  apply le_csInf (insert_nonempty _ _)
  intro r hr
  rcases mem_insert_iff.1 hr with rfl | h
  · exact hd₀
  · exact h.1.le

theorem densityRadius_le_of_critical {μ : Measure X} {n : ℕ} {σ d₀ r : ℝ} {x : X}
    (hd₀ : 0 ≤ d₀) (hr : r ∈ criticalRadii μ n σ x) : densityRadius μ n σ d₀ x ≤ r :=
  csInf_le (densityRadius_candidates_bddBelow μ n σ d₀ x hd₀) (mem_insert_of_mem _ hr)

theorem densityRadius_eq_cap_of_no_critical {μ : Measure X} {n : ℕ} {σ d₀ : ℝ} {x : X}
    (h : criticalRadii μ n σ x = ∅) : densityRadius μ n σ d₀ x = d₀ := by
  simp [densityRadius, h]

theorem densityRadius_eq_min_of_critical_nonempty {μ : Measure X} {n : ℕ}
    {σ d₀ : ℝ} {x : X} (hd₀ : 0 ≤ d₀) (h : (criticalRadii μ n σ x).Nonempty) :
    densityRadius μ n σ d₀ x = min d₀ (sInf (criticalRadii μ n σ x)) := by
  apply le_antisymm
  · exact le_min (densityRadius_le_cap μ n σ d₀ x hd₀)
      (le_csInf h (fun _ hr => densityRadius_le_of_critical hd₀ hr))
  · apply le_csInf (insert_nonempty _ _)
    intro r hr
    rcases mem_insert_iff.1 hr with rfl | hr
    · exact min_le_left _ _
    · have hb : BddBelow (criticalRadii μ n σ x) := ⟨0, fun _ hcrit => hcrit.1.le⟩
      exact (min_le_right _ _).trans (csInf_le hb hr)

theorem densityRadius_zero_measure (n : ℕ) {σ d₀ : ℝ} (hσ : 0 < σ) (x : X) :
    densityRadius (0 : Measure X) n σ d₀ x = d₀ := by
  apply densityRadius_eq_cap_of_no_critical
  ext r
  simp only [mem_empty_iff_false, iff_false]
  intro hr
  have hrpos : 0 < r := hr.1
  have hpos : 0 < σ * r ^ (n - 1) := by positivity
  have hzero : ENNReal.ofReal (σ * r ^ (n - 1)) ≤ 0 := by simpa using hr.2
  exact (ENNReal.ofReal_pos.2 hpos).not_ge hzero

theorem closedBall_measure_lt_threshold_of_lt_densityRadius
    {μ : Measure X} {n : ℕ} {σ d₀ r : ℝ} {x : X}
    (hd₀ : 0 ≤ d₀) (hr : 0 < r) (hbelow : r < densityRadius μ n σ d₀ x) :
    μ (closedBall x r) < ENNReal.ofReal (σ * r ^ (n - 1)) := by
  by_contra! h
  exact hbelow.not_ge (densityRadius_le_of_critical hd₀ ⟨hr, h⟩)

theorem real_closedBall_measure_lt_threshold_of_lt_densityRadius
    {μ : Measure X} {n : ℕ} {σ d₀ r : ℝ} {x : X}
    (hσ : 0 < σ) (hd₀ : 0 ≤ d₀) (hr : 0 < r) (hbelow : r < densityRadius μ n σ d₀ x) :
    μ.real (closedBall x r) < σ * r ^ (n - 1) := by
  have h := closedBall_measure_lt_threshold_of_lt_densityRadius hd₀ hr hbelow
  have hfin : μ (closedBall x r) ≠ ∞ := (h.trans_le le_top).ne
  rw [← ENNReal.toReal_ofReal (show 0 ≤ σ * r ^ (n - 1) by positivity)]
  exact (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).2 h

/-- An established interval of strict subcriticality gives a lower bound
for the capped infimum. -/
theorem le_densityRadius_of_subcritical {μ : Measure X} {n : ℕ} {σ d₀ l : ℝ} {x : X}
    (hl : l ≤ d₀)
    (h : ∀ r, 0 < r → r < l → μ (closedBall x r) <
      ENNReal.ofReal (σ * r ^ (n - 1))) :
    l ≤ densityRadius μ n σ d₀ x := by
  apply le_csInf (insert_nonempty _ _)
  intro r hr
  rcases mem_insert_iff.1 hr with rfl | hcrit
  · exact hl
  · exact le_of_not_gt (fun hlt => (h r hcrit.1 hlt).not_ge hcrit.2)

/-- Uniform small-ball growth at one fixed configuration gives uniform
positivity of the density radius. The bound allows the growth constant,
and even the measure itself, to vanish. -/
theorem densityRadius_lower_bound_of_small_ball_growth
    (μ : Measure X) [IsFiniteMeasure μ] {n : ℕ} {σ d₀ R K : ℝ}
    (hn : 0 < n) (hσ : 0 < σ) (hd₀ : 0 < d₀) (hR : 0 < R) (hK : 0 ≤ K)
    (hgrowth : ∀ x r, 0 < r → r < R → μ.real (closedBall x r) ≤ K * r ^ n) :
    ∃ a > 0, ∀ x, a ≤ densityRadius μ n σ d₀ x := by
  let a := min d₀ (min R (σ / (K + 1)))
  have ha : 0 < a := lt_min hd₀ (lt_min hR (by positivity))
  refine ⟨a, ha, fun x => le_densityRadius_of_subcritical (min_le_left _ _) ?_⟩
  intro r hr hra
  have hrR : r < R := hra.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrK : r < σ / (K + 1) :=
    hra.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hK' : K * r < σ := by
    have hh := (lt_div_iff₀ (show 0 < K + 1 by positivity)).1 hrK
    linarith
  have hpow : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have hmass : μ.real (closedBall x r) < σ * r ^ (n - 1) := by
    calc
      μ.real (closedBall x r) ≤ K * r ^ n := hgrowth x r hr hrR
      _ = (K * r) * r ^ (n - 1) := by
        nth_rw 1 [← hpow]
        rw [pow_succ]
        ring
      _ < σ * r ^ (n - 1) := mul_lt_mul_of_pos_right hK' (pow_pos hr _)
  have hval : 0 ≤ σ * r ^ (n - 1) := by positivity
  apply (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).1
  simpa [Measure.real, ENNReal.toReal_ofReal hval] using hmass

/-- Above an uncapped infimum, larger closed balls already contain the
mass of the critical scale. No assertion at the cap is required. -/
theorem threshold_le_closedBall_above_densityRadius
    {μ : Measure X} {n : ℕ} {σ d₀ R : ℝ} {x : X}
    (hσ : 0 ≤ σ) (hd₀ : 0 ≤ d₀) (hcap : densityRadius μ n σ d₀ x < d₀)
    (hR : densityRadius μ n σ d₀ x < R) :
    ENNReal.ofReal (σ * (densityRadius μ n σ d₀ x) ^ (n - 1)) ≤ μ (closedBall x R) := by
  have hinf : sInf (insert d₀ (criticalRadii μ n σ x)) < min d₀ R := lt_min hcap hR
  obtain ⟨r, hr, hrlt⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) hinf
  have hcrit : r ∈ criticalRadii μ n σ x := by
    rcases mem_insert_iff.1 hr with rfl | h
    · exact False.elim (hrlt.not_ge (min_le_left _ _))
    · exact h
  have hpow := pow_le_pow_left₀ (densityRadius_nonneg μ n σ d₀ x hd₀)
    (densityRadius_le_of_critical hd₀ hcrit) (n - 1)
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow hσ)).trans
    (hcrit.2.trans (measure_mono (closedBall_subset_closedBall (hrlt.le.trans (min_le_right _ _)))))

/-- Right continuity for closed-ball mass. -/
theorem tendsto_measure_closedBall_from_above [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (x : X) (r : ℝ) :
    Tendsto (fun R : ℝ => μ (closedBall x R)) (𝓝[Set.Ioi r] r) (𝓝 (μ (closedBall x r))) := by
  have hInter : (⋂ R > r, closedBall x R) = closedBall x r := by
    ext y
    simp only [mem_iInter, mem_closedBall]
    constructor
    · intro h
      by_contra! hlt
      exact (not_le_of_gt (show (r + dist y x) / 2 < dist y x by linarith))
        (h ((r + dist y x) / 2) (by linarith))
    · intro hy R hR
      exact hy.trans hR.le
  rw [← hInter]
  exact tendsto_measure_biInter_gt (s := fun R : ℝ => closedBall x R)
    (fun _ _ => measurableSet_closedBall.nullMeasurableSet)
    (fun _ _ _ h => closedBall_subset_closedBall h)
    ⟨r + 1, by linarith, measure_ne_top μ _⟩

/-- An uncapped positive density radius is attained by its closed ball. -/
theorem densityRadius_critical_of_lt_cap [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {n : ℕ} {σ d₀ : ℝ} {x : X}
    (hσ : 0 ≤ σ) (hd₀ : 0 ≤ d₀) (hpos : 0 < densityRadius μ n σ d₀ x)
    (hcap : densityRadius μ n σ d₀ x < d₀) :
    densityRadius μ n σ d₀ x ∈ criticalRadii μ n σ x := by
  refine ⟨hpos, ge_of_tendsto (tendsto_measure_closedBall_from_above μ x _) ?_⟩
  have hmem : ∀ᶠ R in 𝓝[Ioi (densityRadius μ n σ d₀ x)] (densityRadius μ n σ d₀ x),
      R ∈ Ioi (densityRadius μ n σ d₀ x) := self_mem_nhdsWithin
  exact hmem.mono (fun R hR => threshold_le_closedBall_above_densityRadius hσ hd₀ hcap hR)

/-- The ball inclusion underlying the displacement estimates. -/
theorem closedBall_mass_le_after_center_shift (μ : Measure X) (x y : X) (r : ℝ) :
    μ (closedBall x r) ≤ μ (closedBall y (r + dist x y)) :=
  measure_mono (closedBall_subset_closedBall' le_rfl)

/-- Quasi-monotonicity of (n)-dimensional closed-ball density on the
small-radius range. The comparison factor allows passage to chord radii. -/
def RadialMassGrowth (μ : Measure X) (n : ℕ) (d₀ A : ℝ) : Prop :=
  ∀ x r R, 0 < r → r ≤ R → R ≤ d₀ →
    μ.real (closedBall x r) ≤ A * (r / R) ^ n * μ.real (closedBall x R)

/-- Transfer the radial estimate from open balls to closed balls. A
twofold enlargement suffices and retains an exact zero-mass bound. -/
theorem radialMassGrowth_of_open_ball_growth (μ : Measure X) [IsFiniteMeasure μ]
    {n : ℕ} {d₀ A : ℝ} (hA : 1 ≤ A)
    (hopen : ∀ x r R, 0 < r → r ≤ R → R ≤ d₀ →
      μ.real (ball x r) ≤ A * (r / R) ^ n * μ.real (ball x R)) :
    RadialMassGrowth μ n d₀ (A * 2 ^ n) := by
  intro x r R hr hrR hRd
  have hR : 0 < R := hr.trans_le hrR
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  by_cases hsmall : 2 * r ≤ R
  · have hsub : closedBall x r ⊆ ball x (2 * r) := closedBall_subset_ball (by linarith)
    have hball : μ.real (ball x R) ≤ μ.real (closedBall x R) :=
      measureReal_mono ball_subset_closedBall (measure_ne_top μ _)
    calc
      μ.real (closedBall x r) ≤ μ.real (ball x (2 * r)) :=
        measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ A * ((2 * r) / R) ^ n * μ.real (ball x R) :=
        hopen x (2 * r) R (by positivity) hsmall hRd
      _ ≤ A * ((2 * r) / R) ^ n * μ.real (closedBall x R) :=
        mul_le_mul_of_nonneg_left hball (by positivity)
      _ = (A * 2 ^ n) * (r / R) ^ n * μ.real (closedBall x R) := by
        rw [show (2 * r) / R = 2 * (r / R) by ring, mul_pow]
        ring
  · have hratio : (1 : ℝ) ≤ (2 * r) / R := (le_div_iff₀ hR).2 (by linarith)
    have hpow : (1 : ℝ) ≤ ((2 * r) / R) ^ n := by
      simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hratio n
    have hfactor : (1 : ℝ) ≤ (A * 2 ^ n) * (r / R) ^ n := by
      calc
        1 ≤ A * ((2 * r) / R) ^ n := by nlinarith
        _ = (A * 2 ^ n) * (r / R) ^ n := by
          rw [show (2 * r) / R = 2 * (r / R) by ring, mul_pow]
          ring
    calc
      μ.real (closedBall x r) ≤ μ.real (closedBall x R) :=
        measureReal_mono (closedBall_subset_closedBall hrR) (measure_ne_top μ _)
      _ ≤ (A * 2 ^ n) * (r / R) ^ n * μ.real (closedBall x R) := by
        exact le_mul_of_one_le_left ENNReal.toReal_nonneg hfactor

/-- At one fixed configuration, radial growth and finiteness of the
measure already give a uniform positive lower bound for all centers. -/
theorem densityRadius_uniform_pos_of_radial_growth (μ : Measure X) [IsFiniteMeasure μ]
    {n : ℕ} {σ d₀ A : ℝ} (hn : 0 < n) (hσ : 0 < σ) (hd₀ : 0 < d₀)
    (hA : 0 ≤ A) (hmon : RadialMassGrowth μ n d₀ A) :
    ∃ a > 0, ∀ x, a ≤ densityRadius μ n σ d₀ x := by
  let K := A * μ.real univ / d₀ ^ n
  have hK : 0 ≤ K := by
    exact div_nonneg (mul_nonneg hA ENNReal.toReal_nonneg) (pow_nonneg hd₀.le _)
  refine densityRadius_lower_bound_of_small_ball_growth μ hn hσ hd₀ hd₀ hK ?_
  intro x r hr hrd
  calc
    μ.real (closedBall x r) ≤ A * (r / d₀) ^ n * μ.real (closedBall x d₀) :=
      hmon x r d₀ hr hrd.le le_rfl
    _ ≤ A * (r / d₀) ^ n * μ.real univ :=
      mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _) (measure_ne_top μ _))
        (by positivity)
    _ = K * r ^ n := by dsimp [K]; rw [div_pow]; ring

/-- Preserve the exact local density multiplier in the recentered upper
growth bound. In particular, a comparison ball of zero mass gives zero
mass on every tested subball. -/
theorem recentered_growth_with_local_density (μ : Measure X) [IsFiniteMeasure μ]
    {n : ℕ} {σ R d₀ A l : ℝ} {x y : X} (hn : 0 < n) (hσ : 0 < σ)
    (hR : 0 < R) (hRd : R ≤ d₀) (hA : 0 ≤ A)
    (hmon : RadialMassGrowth μ n d₀ A)
    (hxy : dist y x ≤ R / 2) (hl : 0 < l) (hlR : l ≤ R / 2) :
    let δ := μ.real (closedBall x R) / (σ * R ^ (n - 1))
    μ.real (closedBall y l) ≤ (A * 2 ^ n) * δ * (σ / R) * l ^ n := by
  dsimp only
  have hsub : closedBall y (R / 2) ⊆ closedBall x R :=
    closedBall_subset_closedBall' (by linarith)
  have hmass := measureReal_mono hsub (measure_ne_top μ _)
  have hpow : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  calc
    μ.real (closedBall y l) ≤ A * (l / (R / 2)) ^ n * μ.real (closedBall y (R / 2)) :=
      hmon y l (R / 2) hl hlR (le_trans (by linarith) hRd)
    _ ≤ A * (l / (R / 2)) ^ n * μ.real (closedBall x R) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = (A * 2 ^ n) * (μ.real (closedBall x R) / (σ * R ^ (n - 1))) *
        (σ / R) * l ^ n := by
      have hpowR : R ^ n = R ^ (n - 1) * R := by nth_rw 1 [← hpow]; rw [pow_succ]
      rw [show l / (R / 2) = (2 * l) / R by ring, div_pow, mul_pow, hpowR]
      field_simp [hR.ne', hσ.ne']

/-- The small-ball upper bound of (4.1), using the strict subcriticality
of the half-radius even at centers where the density radius is capped. -/
theorem closedBall_growth_near_densityRadius (μ : Measure X) [IsFiniteMeasure μ]
    {n : ℕ} {σ d₀ A l : ℝ} {x y : X} (hn : 0 < n) (hσ : 0 < σ)
    (hd₀ : 0 ≤ d₀) (hA : 0 ≤ A) (hmon : RadialMassGrowth μ n d₀ A)
    (hpos : 0 < densityRadius μ n σ d₀ x)
    (hxy : dist y x ≤ densityRadius μ n σ d₀ x / 4)
    (hl : 0 < l) (hlx : l ≤ densityRadius μ n σ d₀ x / 4) :
    μ.real (closedBall y l) ≤ (2 * A * 2 ^ n) *
      (σ / densityRadius μ n σ d₀ x) * l ^ n := by
  let d := densityRadius μ n σ d₀ x
  have hR : 0 < d / 2 := by change 0 < d at hpos; positivity
  have hcap : d / 2 ≤ d₀ :=
    (show d / 2 ≤ d by linarith).trans (densityRadius_le_cap μ n σ d₀ x hd₀)
  have hbelow : d / 2 < d := by linarith
  have hmass := real_closedBall_measure_lt_threshold_of_lt_densityRadius
    hσ hd₀ hR hbelow
  let δ := μ.real (closedBall x (d / 2)) / (σ * (d / 2) ^ (n - 1))
  have hδ : δ ≤ 1 := (div_le_one (by positivity)).2 hmass.le
  have hnear : dist y x ≤ (d / 2) / 2 := by change dist y x ≤ d / 4 at hxy; linarith
  have hsmall : l ≤ (d / 2) / 2 := by change l ≤ d / 4 at hlx; linarith
  calc
    μ.real (closedBall y l) ≤ (A * 2 ^ n) * δ * (σ / (d / 2)) * l ^ n :=
      recentered_growth_with_local_density μ hn hσ hR hcap hA hmon hnear hl hsmall
    _ ≤ (A * 2 ^ n) * 1 * (σ / (d / 2)) * l ^ n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hδ (by positivity)) (by positivity)) (by positivity)
    _ = (2 * A * 2 ^ n) * (σ / d) * l ^ n := by
      have hd : d ≠ 0 := hpos.ne'
      field_simp [hd]

/-- Lower comparison of nearby density radii. This uses an upper density
bound, and therefore also covers zero mass. -/
theorem densityRadius_near_lower (μ : Measure X) [IsFiniteMeasure μ]
    {n : ℕ} {σ d₀ A : ℝ} {x y : X} (hn : 0 < n) (hσ : 0 < σ)
    (hd₀ : 0 ≤ d₀) (hA : 0 ≤ A) (hmon : RadialMassGrowth μ n d₀ A)
    (hpos : 0 < densityRadius μ n σ d₀ x)
    (hxy : dist y x ≤ densityRadius μ n σ d₀ x / 4) :
    densityRadius μ n σ d₀ x / (4 + 2 * A * 2 ^ n) ≤ densityRadius μ n σ d₀ y := by
  let d := densityRadius μ n σ d₀ x
  let C := 2 * A * 2 ^ n
  have hd : 0 < d := hpos
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hden : 0 < 4 + C := by positivity
  have hquarter : d / (4 + C) ≤ d / 4 := by
    apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg (div_nonneg hd.le (by norm_num : (0 : ℝ) ≤ 4)) hC]
  change d / (4 + C) ≤ densityRadius μ n σ d₀ y
  apply le_densityRadius_of_subcritical
    (hquarter.trans ((show d / 4 ≤ d by linarith).trans (densityRadius_le_cap μ n σ d₀ x hd₀)))
  intro r hr hrbelow
  have hCr : C * r / d < 1 := by
    have hh := (lt_div_iff₀ hden).1 hrbelow
    exact (div_lt_one hd).2 (by linarith)
  have hpow : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have hmass : μ.real (closedBall y r) < σ * r ^ (n - 1) := by
    calc
      μ.real (closedBall y r) ≤ C * (σ / d) * r ^ n :=
        closedBall_growth_near_densityRadius μ hn hσ hd₀ hA hmon hpos hxy hr
          (hrbelow.le.trans hquarter)
      _ = (C * r / d) * (σ * r ^ (n - 1)) := by
        nth_rw 1 [← hpow]
        rw [pow_succ]
        ring
      _ < σ * r ^ (n - 1) := mul_lt_of_lt_one_left (by positivity) hCr
  apply (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).1
  simpa [Measure.real, ENNReal.toReal_ofReal (show 0 ≤ σ * r ^ (n - 1) by positivity)] using hmass

/-- Upper comparison of nearby radii. An uncapped critical ball can be
recentered and expanded until it reaches the threshold at the new center. -/
theorem densityRadius_near_upper [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {n : ℕ} {σ d₀ A : ℝ} {x y : X} (hn : 0 < n) (hσ : 0 < σ)
    (hd₀ : 0 ≤ d₀) (hA : 1 ≤ A) (hmon : RadialMassGrowth μ n d₀ A)
    (hpos : 0 < densityRadius μ n σ d₀ x)
    (hxy : dist y x ≤ densityRadius μ n σ d₀ x / 4) :
    densityRadius μ n σ d₀ y ≤ (A * 2 ^ n) * densityRadius μ n σ d₀ x := by
  let d := densityRadius μ n σ d₀ x
  let R := (A * 2 ^ n) * d
  change densityRadius μ n σ d₀ y ≤ R
  have hd : 0 < d := hpos
  have hAp : 0 < A := by linarith
  have hR : 0 < R := by dsimp [R]; positivity
  by_cases hcap : d₀ ≤ R
  · exact (densityRadius_le_cap μ n σ d₀ y hd₀).trans hcap
  have hRd := lt_of_not_ge hcap
  have hpowTwo : (2 : ℝ) ≤ 2 ^ n := by
    simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 1 ≤ n by omega)
  have h₂d : 2 * d ≤ R :=
    (mul_le_mul_of_nonneg_right hpowTwo hd.le).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hA) hd.le)
  have hdcap : d < d₀ := (show d ≤ 2 * d by linarith).trans_lt (h₂d.trans_lt hRd)
  have hcrit := densityRadius_critical_of_lt_cap hσ.le hd₀ hd hdcap
  have hcritReal : σ * d ^ (n - 1) ≤ μ.real (closedBall x d) := by
    have hmass := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top μ _)).2 hcrit.2
    simpa [Measure.real, d, ENNReal.toReal_ofReal (show 0 ≤ σ * d ^ (n - 1) by positivity)]
      using hmass
  have hsub : closedBall x d ⊆ closedBall y (2 * d) := by
    apply closedBall_subset_closedBall'
    rw [dist_comm x y]
    change dist y x ≤ d / 4 at hxy
    linarith
  have hmono := hmon y (2 * d) R (by positivity) h₂d hRd.le
  have hmass := hcritReal.trans ((measureReal_mono hsub (measure_ne_top μ _)).trans hmono)
  have hp : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have hdpow : d ^ n = d ^ (n - 1) * d := by nth_rw 1 [← hp]; rw [pow_succ]
  have hRpow : R ^ n = R ^ (n - 1) * R := by nth_rw 1 [← hp]; rw [pow_succ]
  have hscale : (A * (2 * d / R) ^ n) * (σ * R ^ (n - 1)) = σ * d ^ (n - 1) := by
    calc
      (A * (2 * d / R) ^ n) * (σ * R ^ (n - 1)) =
          (A * 2 ^ n * d / R) * (σ * d ^ (n - 1)) := by
        rw [div_pow, mul_pow, hdpow, hRpow]
        field_simp [hR.ne']
      _ = σ * d ^ (n - 1) := by
        change (R / R) * (σ * d ^ (n - 1)) = _
        rw [div_self hR.ne', one_mul]
  have hcritR : σ * R ^ (n - 1) ≤ μ.real (closedBall y R) :=
    le_of_mul_le_mul_left (hscale.trans_le hmass) (by positivity)
  apply densityRadius_le_of_critical hd₀
  refine ⟨hR, (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top μ _)).1 ?_⟩
  simpa [Measure.real, ENNReal.toReal_ofReal (show 0 ≤ σ * R ^ (n - 1) by positivity)]
    using hcritR

/-- A radius field has a canonical minorant formed by taking the infimum
of cones of slope one. -/
noncomputable def radiusLowerEnvelope (ρ : X → ℝ) (x : X) : ℝ :=
  sInf (range (fun y => ρ y + dist x y))

omit [MeasurableSpace X] in
theorem radiusLowerEnvelope_le_add_dist (ρ : X → ℝ) (hρ : ∀ y, 0 ≤ ρ y) (x y : X) :
    radiusLowerEnvelope ρ x ≤ ρ y + dist x y := by
  apply csInf_le
  · exact ⟨0, forall_mem_range.2 (fun z => add_nonneg (hρ z) dist_nonneg)⟩
  · exact mem_range_self y

omit [MeasurableSpace X] in
theorem radiusLowerEnvelope_lipschitz (ρ : X → ℝ) (hρ : ∀ y, 0 ≤ ρ y) :
    LipschitzWith 1 (radiusLowerEnvelope ρ) := by
  have hshift (x y : X) : radiusLowerEnvelope ρ x - dist x y ≤ radiusLowerEnvelope ρ y := by
    apply le_csInf ⟨_, mem_range_self y⟩
    rintro _ ⟨z, rfl⟩
    linarith [radiusLowerEnvelope_le_add_dist ρ hρ x z, dist_triangle x y z]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  have h₁ := hshift x y
  have h₂ := hshift y x
  rw [dist_comm y x] at h₂
  constructor <;> linarith

omit [MeasurableSpace X] in
/-- Local comparability makes the slope-one minorant retain the same
radius scale. -/
theorem radiusLowerEnvelope_lower_of_near (ρ : X → ℝ) (hρ : ∀ y, 0 ≤ ρ y)
    (x : X) {a b : ℝ} (hnear : ∀ y, dist x y ≤ a → b ≤ ρ y) :
    min a b ≤ radiusLowerEnvelope ρ x := by
  apply le_csInf ⟨_, mem_range_self x⟩
  rintro _ ⟨y, rfl⟩
  by_cases hy : dist x y ≤ a
  · exact (min_le_right _ _).trans ((hnear y hy).trans (le_add_of_nonneg_right dist_nonneg))
  · exact (min_le_left _ _).trans ((lt_of_not_ge hy).le.trans (le_add_of_nonneg_left (hρ y)))

/-- The slope-one minorant of the density radius stays comparable to the
original radius on each configuration satisfying the local density estimate. -/
theorem densityRadius_lowerEnvelope_compare (μ : Measure X) [IsFiniteMeasure μ]
    {n : ℕ} {σ d₀ A : ℝ} (hn : 0 < n) (hσ : 0 < σ)
    (hd₀ : 0 ≤ d₀) (hA : 0 ≤ A) (hmon : RadialMassGrowth μ n d₀ A)
    (x : X) (hpos : 0 < densityRadius μ n σ d₀ x) :
    let ρ := densityRadius μ n σ d₀
    ρ x / (4 + 2 * A * 2 ^ n) ≤ radiusLowerEnvelope ρ x ∧ radiusLowerEnvelope ρ x ≤ ρ x := by
  dsimp only
  let ρ := densityRadius μ n σ d₀
  have hρ (y : X) : 0 ≤ ρ y := densityRadius_nonneg μ n σ d₀ y hd₀
  have hsmall : ρ x / (4 + 2 * A * 2 ^ n) ≤ ρ x / 4 :=
    div_le_div_of_nonneg_left (hρ x) (by norm_num) (by
      linarith [show 0 ≤ 2 * A * 2 ^ n by positivity])
  constructor
  · rw [← min_eq_right hsmall]
    apply radiusLowerEnvelope_lower_of_near ρ hρ x
    intro y hy
    exact densityRadius_near_lower μ hn hσ hd₀ hA hmon hpos (by simpa [dist_comm] using hy)
  · simpa using radiusLowerEnvelope_le_add_dist ρ hρ x x

end YauGap.Sampling
