module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace YauGap.Sampling

open Finset MeasureTheory Metric Set
open scoped BigOperators

/-- Correlation of a square partition in short value intervals. The
bound has no factor depending on the number of profiles. -/
theorem profile_correlation_le_match {R : Type*} (s : Finset R) (φ : R → ℝ → ℝ)
    (η u v : ℝ) (hu : ∑ r ∈ s, φ r u ^ 2 ≤ 1) (hv : ∑ r ∈ s, φ r v ^ 2 ≤ 1)
    (hwidth : ∀ r ∈ s, φ r u ≠ 0 → φ r v ≠ 0 → |u - v| ≤ η) :
    ∑ r ∈ s, φ r u * φ r v ≤ if |u - v| ≤ η then 1 else 0 := by
  split_ifs with hmatch
  · calc
      ∑ r ∈ s, φ r u * φ r v ≤ ∑ r ∈ s, (φ r u ^ 2 + φ r v ^ 2) / 2 := by
        apply sum_le_sum
        intro r _
        nlinarith [sq_nonneg (φ r u - φ r v)]
      _ = ((∑ r ∈ s, φ r u ^ 2) + ∑ r ∈ s, φ r v ^ 2) / 2 := by
        rw [← sum_add_distrib, sum_div]
      _ ≤ 1 := by linarith
  · apply sum_nonpos
    intro r hr
    by_cases hzero : φ r u = 0
    · simp [hzero]
    · have hzero' : φ r v = 0 := by
        by_contra hne
        exact hmatch (hwidth r hr hzero hne)
      simp [hzero']

/-- Oscillation forces a whole smaller ball of discrepancy from the
comparison value, at a radius proportional to the short displacement. -/
theorem exists_discrepancy_ball {X : Type*} [PseudoMetricSpace X]
    (w : X → ℝ) (y : X) (a : ℝ) {b r ε L : ℝ}
    (hb : 0 < b) (hr : 0 < r) (hε : 0 < ε) (hL : 0 ≤ L)
    (hlip : ∀ u ∈ ball y (b * r), ∀ v ∈ ball y (b * r),
      |w u - w v| ≤ (L / r) * dist u v)
    (hosc : ∃ u ∈ ball y (b * r / 3), ∃ v ∈ ball y (b * r / 3),
      ε * b < |w u - w v|) :
    let c := min (1 / 4) (ε / (4 * (L + 1)))
    ∃ z ∈ ball y (b * r / 3),
      ball z (c * (b * r)) ⊆ ball y (3 * (b * r) / 4) ∧
      ball z (c * (b * r)) ⊆ {u | ε * b / 4 < |w u - a|} := by
  dsimp only
  let c := min (1 / 4) (ε / (4 * (L + 1)))
  obtain ⟨u, hu, v, hv, huv⟩ := hosc
  have hpoint : ∃ z ∈ ball y (b * r / 3), ε * b / 2 < |w z - a| := by
    by_cases hu' : ε * b / 2 < |w u - a|
    · exact ⟨u, hu, hu'⟩
    · refine ⟨v, hv, ?_⟩
      have habs : |w u - w v| ≤ |w u - a| + |w v - a| := by
        calc
          |w u - w v| ≤ |w u - a| + |a - w v| := abs_sub_le _ _ _
          _ = |w u - a| + |w v - a| := by rw [abs_sub_comm a (w v)]
      linarith [le_of_not_gt hu']
  obtain ⟨z, hz, hza⟩ := hpoint
  have hbr : 0 < b * r := mul_pos hb hr
  have hc₁ : c ≤ 1 / 4 := min_le_left _ _
  have hc₂ : c ≤ ε / (4 * (L + 1)) := min_le_right _ _
  have hinside : ball z (c * (b * r)) ⊆ ball y (3 * (b * r) / 4) := by
    intro x hx
    have hstep := (mem_ball.1 hx).trans_le (mul_le_mul_of_nonneg_right hc₁ hbr.le)
    have hdist := dist_triangle x z y
    exact mem_ball.2 (by linarith [mem_ball.1 hz])
  refine ⟨z, hz, hinside, ?_⟩
  intro x hx
  have hxy : x ∈ ball y (b * r) := mem_ball.2 (by linarith [mem_ball.1 (hinside hx)])
  have hzy : z ∈ ball y (b * r) := mem_ball.2 (by linarith [mem_ball.1 hz])
  have hsmall : |w z - w x| ≤ ε * b / 4 := by
    calc
      |w z - w x| ≤ (L / r) * dist z x := hlip z hzy x hxy
      _ ≤ (L / r) * (c * (b * r)) := by
        rw [dist_comm]
        exact mul_le_mul_of_nonneg_left (mem_ball.1 hx).le (div_nonneg hL hr.le)
      _ ≤ (L / r) * (ε / (4 * (L + 1)) * (b * r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc₂ hbr.le)
          (div_nonneg hL hr.le)
      _ = (L / (L + 1)) * (ε * b / 4) := by
        have hLp : 0 < L + 1 := by positivity
        field_simp [hr.ne', hLp.ne']
      _ ≤ ε * b / 4 := by
        have hratio : L / (L + 1) ≤ 1 :=
          (div_le_one (by positivity)).2 (by linarith)
        exact mul_le_of_le_one_left (by positivity) hratio
  have habs : |w z - a| ≤ |w z - w x| + |w x - a| := abs_sub_le _ _ _
  exact show ε * b / 4 < |w x - a| by linarith

/-- A ball probability lower bound yields the mismatch probability lower bound. -/
theorem mismatch_mass_of_oscillation {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν]
    (w : X → ℝ) (y : X) (a : ℝ) {b r ε L p : ℝ}
    (hb : 0 < b) (hr : 0 < r) (hε : 0 < ε) (hL : 0 ≤ L)
    (hlip : ∀ u ∈ ball y (b * r), ∀ v ∈ ball y (b * r),
      |w u - w v| ≤ (L / r) * dist u v)
    (hosc : ∃ u ∈ ball y (b * r / 3), ∃ v ∈ ball y (b * r / 3),
      ε * b < |w u - w v|)
    (hball : ∀ z ∈ ball y (b * r / 3),
      p ≤ ν.real (ball z (min (1 / 4) (ε / (4 * (L + 1))) * (b * r)))) :
    p ≤ ν.real {x | ε * b / 4 < |w x - a|} := by
  obtain ⟨z, hz, _, hsub⟩ := exists_discrepancy_ball w y a hb hr hε hL hlip hosc
  exact (hball z hz).trans (measureReal_mono hsub)

/-- Integrate the pointwise lower bounds with the dyadic square partition. -/
theorem exceptional_mass_le_weighted_mismatch {R Y : Type*} [MeasurableSpace Y]
    (s : Finset R) (μ : Measure Y) [IsFiniteMeasure μ]
    (E : Set Y) (hE : MeasurableSet E) (cut mismatch : R → Y → ℝ)
    {p : ℝ} (hp : 0 < p)
    (hnonneg : ∀ r ∈ s, ∀ y, 0 ≤ mismatch r y)
    (hpartition : ∀ y ∈ E, ∑ r ∈ s, cut r y ^ 2 = 1)
    (hprobability : ∀ y ∈ E, ∀ r ∈ s, cut r y ≠ 0 → p ≤ mismatch r y)
    (hint : ∀ r ∈ s, Integrable (fun y => cut r y ^ 2 * mismatch r y) μ) :
    μ.real E ≤ (∑ r ∈ s, ∫ y, cut r y ^ 2 * mismatch r y ∂μ) / p := by
  classical
  have hpoint (y : Y) :
      E.indicator (fun _ => p) y ≤ ∑ r ∈ s, cut r y ^ 2 * mismatch r y := by
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy]
      calc
        p = (∑ r ∈ s, cut r y ^ 2) * p := by rw [hpartition y hy, one_mul]
        _ = ∑ r ∈ s, cut r y ^ 2 * p := by rw [sum_mul]
        _ ≤ ∑ r ∈ s, cut r y ^ 2 * mismatch r y := by
          apply sum_le_sum
          intro r hr
          by_cases hzero : cut r y = 0
          · simp [hzero]
          · exact mul_le_mul_of_nonneg_left (hprobability y hy r hr hzero) (sq_nonneg _)
    · rw [indicator_of_notMem hy]
      exact sum_nonneg (fun r hr => mul_nonneg (sq_nonneg _) (hnonneg r hr y))
  have h := integral_mono ((integrable_const p).indicator hE) (integrable_finsetSum s hint)
    hpoint
  rw [integral_indicator hE, integral_finsetSum s hint] at h
  exact (le_div_iff₀ hp).2
    (by simpa [integral_const, smul_eq_mul, Measure.real] using h)

/-- Section 6.3, from a mismatch integral to the measure of the centers with
large oscillation. The rotation law enters through its lower bound on
small ambient balls. The surface and ambient spaces are distinct. -/
theorem oscillation_mass_le_short_rotation {R Y X : Type*} [MeasurableSpace Y]
    [PseudoMetricSpace X] [MeasurableSpace X]
    (s : Finset R) (μ : Measure Y) [IsFiniteMeasure μ]
    (E : Set Y) (hE : MeasurableSet E) (embed : Y → X) (f : Y → ℝ) (w : X → ℝ)
    (cut : R → Y → ℝ) (radii : R → ℝ) (smallRadius : Y → ℝ)
    (K : R → Y → Measure X) (hfin : ∀ r y, IsFiniteMeasure (K r y))
    {b ε L p : ℝ} (hb : 0 < b) (hε : 0 < ε) (hL : 0 ≤ L) (hp : 0 < p)
    (hr : ∀ r ∈ s, 0 < radii r)
    (hpartition : ∀ y ∈ E, ∑ r ∈ s, cut r y ^ 2 = 1)
    (hosc : ∀ y ∈ E, ∃ u ∈ ball (embed y) (smallRadius y),
      ∃ v ∈ ball (embed y) (smallRadius y), ε * b < |w u - w v|)
    (hcompare : ∀ y ∈ E, ∀ r ∈ s, cut r y ≠ 0 → smallRadius y ≤ b * radii r / 3)
    (hlip : ∀ y ∈ E, ∀ r ∈ s, cut r y ≠ 0 →
      ∀ u ∈ ball (embed y) (b * radii r), ∀ v ∈ ball (embed y) (b * radii r),
        |w u - w v| ≤ (L / radii r) * dist u v)
    (hinner : ∀ y ∈ E, ∀ r ∈ s, cut r y ≠ 0 →
      ∀ z ∈ ball (embed y) (b * radii r / 3),
        p ≤ (K r y).real (ball z (min (1 / 4) (ε / (4 * (L + 1))) * (b * radii r))))
    (hint : ∀ r ∈ s, Integrable (fun y =>
      cut r y ^ 2 * (K r y).real {z | ε * b / 4 < |w z - f y|}) μ) :
    μ.real E ≤ (∑ r ∈ s, ∫ y,
      cut r y ^ 2 * (K r y).real {z | ε * b / 4 < |w z - f y|} ∂μ) / p := by
  refine exceptional_mass_le_weighted_mismatch s μ E hE cut
    (fun r y => (K r y).real {z | ε * b / 4 < |w z - f y|}) hp
    (fun _ _ _ => ENNReal.toReal_nonneg) hpartition ?_ hint
  intro y hy r hrs hcut
  have := hfin r y
  obtain ⟨u, hu, v, hv, huv⟩ := hosc y hy
  have hsub : ball (embed y) (smallRadius y) ⊆ ball (embed y) (b * radii r / 3) :=
    ball_subset_ball (hcompare y hy r hrs hcut)
  exact mismatch_mass_of_oscillation (K r y) w (embed y) (f y) hb (hr r hrs) hε hL
    (hlip y hy r hrs hcut) ⟨u, hsub hu, v, hsub hv, huv⟩ (hinner y hy r hrs hcut)

/-- The total mass of the enlarged balls is at least the covered mass. -/
theorem mass_le_sum_of_cover {R Y : Type*} [MeasurableSpace Y]
    (s : Finset R) (μ : Measure Y) [IsFiniteMeasure μ]
    (E : Set Y) (B : R → Set Y) (hcover : E ⊆ ⋃ r ∈ s, B r) :
    μ.real E ≤ ∑ r ∈ s, μ.real (B r) :=
  (measureReal_mono hcover (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le s B)

/-- Bounded pointwise overlap controls the sum of the local integrals.
The same estimate applies to the restricted exceptional masses by choosing
the energy density to be the indicator of the exceptional set. -/
theorem sum_setIntegral_le_of_overlap {R Y : Type*} [MeasurableSpace Y]
    (s : Finset R) (μ : Measure Y) (B : R → Set Y) (g : Y → ℝ) (L : ℝ)
    (hB : ∀ r ∈ s, MeasurableSet (B r)) (hg : Integrable g μ) (hnonneg : ∀ y, 0 ≤ g y)
    (hoverlap : ∀ y, ∑ r ∈ s, (B r).indicator (fun _ => (1 : ℝ)) y ≤ L) :
    ∑ r ∈ s, (∫ y in B r, g y ∂μ) ≤ L * ∫ y, g y ∂μ := by
  classical
  have hpoint (y : Y) : ∑ r ∈ s, (B r).indicator g y ≤ L * g y := by
    calc
      ∑ r ∈ s, (B r).indicator g y =
          ∑ r ∈ s, (B r).indicator (fun _ => (1 : ℝ)) y * g y := by
        apply sum_congr rfl
        intro r _
        by_cases hy : y ∈ B r <;> simp [hy]
      _ = (∑ r ∈ s, (B r).indicator (fun _ => (1 : ℝ)) y) * g y := by rw [sum_mul]
      _ ≤ L * g y := mul_le_mul_of_nonneg_right (hoverlap y) (hnonneg y)
  have hi : ∀ r ∈ s, Integrable ((B r).indicator g) μ :=
    fun r hr => hg.indicator (hB r hr)
  have h := integral_mono (integrable_finsetSum s hi) (hg.const_mul L) hpoint
  rw [integral_finsetSum s hi, integral_const_mul] at h
  exact (sum_congr rfl (fun r hr => (integral_indicator (hB r hr)).symm)).trans_le h

/-- The bounded-overlap estimate for the exceptional masses in §6.4. -/
theorem sum_inter_mass_le_of_overlap {R Y : Type*} [MeasurableSpace Y]
    (s : Finset R) (μ : Measure Y) [IsFiniteMeasure μ] (B : R → Set Y) (E : Set Y)
    (L : ℝ) (hB : ∀ r ∈ s, MeasurableSet (B r)) (hE : MeasurableSet E)
    (hoverlap : ∀ y, ∑ r ∈ s, (B r).indicator (fun _ => (1 : ℝ)) y ≤ L) :
    ∑ r ∈ s, μ.real (E ∩ B r) ≤ L * μ.real E := by
  have h := sum_setIntegral_le_of_overlap s μ B (E.indicator (fun _ => (1 : ℝ))) L hB
    ((integrable_const (1 : ℝ)).indicator hE)
    (fun y => indicator_nonneg (fun _ _ => zero_le_one) y) hoverlap
  rw [integral_indicator hE] at h
  calc
    ∑ r ∈ s, μ.real (E ∩ B r) = ∑ r ∈ s, (∫ y in B r,
        E.indicator (fun _ => (1 : ℝ)) y ∂μ) := by
      apply sum_congr rfl
      intro r hr
      rw [setIntegral_indicator hE, inter_comm (B r) E]
      simp [integral_const, smul_eq_mul, Measure.real]
    _ ≤ L * (∫ y in E, (1 : ℝ) ∂μ) := h
    _ = L * μ.real E := by
      simp [integral_const, smul_eq_mul, Measure.real]

/-- A disjoint family has pointwise overlap at most one. -/
theorem sum_indicators_le_one_of_disjoint {R Y : Type*}
    (s : Finset R) (B : R → Set Y)
    (hdisjoint : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → Disjoint (B r) (B t)) (y : Y) :
    ∑ r ∈ s, (B r).indicator (fun _ => (1 : ℝ)) y ≤ 1 := by
  classical
  by_cases h : ∃ r ∈ s, y ∈ B r
  · obtain ⟨r, hr, hyr⟩ := h
    have hEq : ∑ t ∈ s, (B t).indicator (fun _ => (1 : ℝ)) y =
        ∑ t ∈ s, if t = r then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro t ht
      by_cases htr : t = r
      · subst t
        simp [hyr]
      · have hyt : y ∉ B t := Set.disjoint_left.1 (hdisjoint r hr t ht (Ne.symm htr)) hyr
        simp [htr, hyt]
    rw [hEq]
    simp [hr]
  · have hEq : ∑ t ∈ s, (B t).indicator (fun _ => (1 : ℝ)) y = 0 := by
      apply sum_eq_zero
      intro t ht
      exact indicator_of_notMem (fun hyt => h ⟨t, ht, hyt⟩) _
    rw [hEq]
    exact zero_le_one

/-- The disjoint original balls consume the weighted volume cost in
(6.8). The lower volume power `n + 1` combines with the inverse-square
density to yield the weight with power `n - 1`. -/
theorem sum_density_cost_le_of_disjoint {R Y : Type*} [MeasurableSpace Y]
    (s : Finset R) (ν : Measure Y) [IsFiniteMeasure ν] (B : R → Set Y)
    (g : Y → ℝ) (n : ℕ) (radius : R → ℝ) {σ a v : ℝ}
    (hσ : 0 < σ) (ha : 0 < a) (hv : 0 < v)
    (hr : ∀ r ∈ s, 0 < radius r)
    (hB : ∀ r ∈ s, MeasurableSet (B r)) (hg : Integrable g ν)
    (hnonneg : ∀ y, 0 ≤ g y)
    (hdisjoint : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → Disjoint (B r) (B t))
    (hvol : ∀ r ∈ s, v * radius r ^ (n + 1) ≤ ν.real (B r))
    (hdensity : ∀ r ∈ s, ∀ y ∈ B r, a * σ / radius r ^ 2 ≤ g y) :
    ∑ r ∈ s, σ * radius r ^ ((n : ℤ) - 1) ≤ (∫ y, g y ∂ν) / (a * v) := by
  apply (le_div_iff₀ (mul_pos ha hv)).2
  rw [sum_mul]
  have hlocalDensity (r : R) (hrs : r ∈ s) :
      (σ * radius r ^ ((n : ℤ) - 1)) * (a * v) ≤ ∫ y in B r, g y ∂ν := by
    have hrpos := hr r hrs
    have hloc := setIntegral_mono_on
      (integrable_const (a * σ / radius r ^ 2)) hg.integrableOn (hB r hrs) (hdensity r hrs)
    rw [integral_const] at hloc
    have hcost : 0 ≤ a * σ / radius r ^ 2 := by positivity
    calc
      (σ * radius r ^ ((n : ℤ) - 1)) * (a * v) =
          (v * radius r ^ (n + 1)) * (a * σ / radius r ^ 2) := by
        rw [zpow_natCast_sub_one₀ hrpos.ne', pow_succ]
        field_simp [hrpos.ne']
      _ ≤ ν.real (B r) * (a * σ / radius r ^ 2) :=
        mul_le_mul_of_nonneg_right (hvol r hrs) hcost
      _ ≤ ∫ y in B r, g y ∂ν := by simpa [smul_eq_mul, Measure.real] using hloc
  refine (sum_le_sum hlocalDensity).trans ?_
  simpa using sum_setIntegral_le_of_overlap s ν B g 1 hB hg hnonneg
      (sum_indicators_le_one_of_disjoint s B hdisjoint)

end YauGap.Sampling
