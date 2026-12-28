module

public import YauGap.Sampling.VolumeDyadic
public import YauGap.Sampling.VolumeMeasurable
public import YauGap.Sampling.VolumeShells

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Metric Set
open scoped Topology

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

theorem volumeDyadicRadius_pos {R : ℝ} (hR : 0 < R) (j : ℕ) :
    0 < volumeDyadicRadius R j := by
  dsimp [volumeDyadicRadius]
  positivity

theorem volumeDyadicRadius_le_start {R : ℝ} (hR : 0 ≤ R) (j : ℕ) :
    volumeDyadicRadius R j ≤ R := div_le_self hR (one_le_pow₀ (by norm_num))

/-- The half-open dyadic classes partition the positive scales below the
largest radius. -/
theorem exists_volumeDyadic_band {R d : ℝ} (hd : 0 < d) (hdR : d < R) :
    ∃ j, volumeDyadicRadius R j ≤ d ∧ d < 2 * volumeDyadicRadius R j := by
  classical
  have hfun : volumeDyadicRadius R = fun j => R * (1 / 2 : ℝ) ^ j := by
    funext j
    dsimp [volumeDyadicRadius]
    rw [div_pow, one_pow]
    ring
  have hlim : Tendsto (volumeDyadicRadius R) atTop (𝓝 0) := by
    rw [hfun]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul R
  have hsmall : ∀ᶠ j in atTop, volumeDyadicRadius R j < d := hlim (gt_mem_nhds hd)
  have hE : ∃ j, volumeDyadicRadius R j ≤ d := (hsmall.mono (fun _ h => h.le)).exists
  let j := Nat.find hE
  have hj : volumeDyadicRadius R j ≤ d := Nat.find_spec hE
  have hj0 : j ≠ 0 := by
    intro h
    exact hdR.not_ge (by simpa [h, volumeDyadicRadius] using hj)
  have hprev : d < volumeDyadicRadius R (j - 1) :=
    lt_of_not_ge (Nat.find_min hE (by omega))
  have hstep : volumeDyadicRadius R (j - 1) = 2 * volumeDyadicRadius R j := by
    rw [volumeDyadicRadius_eq_mul_of_le R (by omega : j - 1 ≤ j),
      show j - (j - 1) = 1 by omega, pow_one, mul_comm]
  exact ⟨j, hj, hstep ▸ hprev⟩

def volumeRadiusBand (d : X → ℝ) (R : ℝ) (j : ℕ) : Set X :=
  {x | volumeDyadicRadius R j ≤ d x ∧ d x < 2 * volumeDyadicRadius R j}

omit [PseudoMetricSpace X] in
theorem measurableSet_volumeRadiusBand (d : X → ℝ) (hd : Measurable d) (R : ℝ) (j : ℕ) :
    MeasurableSet (volumeRadiusBand d R j) :=
  (measurableSet_le measurable_const hd).inter (measurableSet_lt hd measurable_const)

omit [PseudoMetricSpace X] [MeasurableSpace X] in
theorem volumeRadiusBand_pairwiseDisjoint (d : X → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    Pairwise (fun i j => Disjoint (volumeRadiusBand d R i) (volumeRadiusBand d R j)) := by
  have h (i j : ℕ) (hij : i < j) :
      Disjoint (volumeRadiusBand d R i) (volumeRadiusBand d R j) := by
    have hp : (2 : ℝ) ≤ 2 ^ (j - i) := by
      simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show 1 ≤ j - i by omega)
    have hsep : 2 * volumeDyadicRadius R j ≤ volumeDyadicRadius R i := by
      rw [volumeDyadicRadius_eq_mul_of_le R hij.le, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hp (by dsimp [volumeDyadicRadius]; positivity)
    exact Set.disjoint_left.2 (fun _ hi hj => (hj.2.trans_le hsep).not_ge hi.1)
  intro i j hij
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact h i j hij
  · exact (h j i hji).symm

/-- The center cell of one dyadic radius and one first-shell index. -/
noncomputable def volumeCostCell (μ : Measure X) (n : ℕ) (σ d₀ a : ℝ) (p : ℕ × ℕ) : Set X :=
  let ρ := densityRadius μ n σ d₀
  let r := volumeDyadicRadius (d₀ / 4) p.1
  (volumeRadiusBand ρ (d₀ / 4) p.1 ∩ {x | ρ x < d₀ / 4}) ∩
    firstVolumeShellCell μ (volumeShellRadius r) (a * σ * r ^ (n - 1)) p.2

theorem measurableSet_volumeCostCell [SecondCountableTopology X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (n : ℕ) {σ d₀ a ε : ℝ}
    (hσ : 0 ≤ σ) (hd₀ : 0 ≤ d₀) (hε : 0 < ε)
    (hmin : ∀ x, ε ≤ densityRadius μ n σ d₀ x) (p : ℕ × ℕ) :
    MeasurableSet (volumeCostCell μ n σ d₀ a p) := by
  have hρ := measurable_densityRadius_for_volume μ n hσ hd₀ hε hmin
  exact ((measurableSet_volumeRadiusBand _ hρ _ _).inter
    (measurableSet_lt hρ measurable_const)).inter
      (measurableSet_firstVolumeShellCell μ _ _ _)

theorem volumeCostCell_pairwiseDisjoint (μ : Measure X) (n : ℕ) {σ d₀ a : ℝ}
    (hd₀ : 0 ≤ d₀) : Pairwise (fun p q => Disjoint
      (volumeCostCell μ n σ d₀ a p) (volumeCostCell μ n σ d₀ a q)) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ hne
  by_cases hij : i = j
  · subst j
    have hkl : k ≠ l := by
      intro he
      subst l
      exact hne rfl
    exact Set.disjoint_left.2 (fun _ hx hy =>
      Set.disjoint_left.1 (firstVolumeShellCell_pairwiseDisjoint μ _ _ hkl) hx.2 hy.2)
  · exact Set.disjoint_left.2 (fun _ hx hy =>
      Set.disjoint_left.1
        (volumeRadiusBand_pairwiseDisjoint _ (div_nonneg hd₀ (by norm_num)) hij)
        hx.1.1 hy.1.1)

theorem iUnion_volumeCostCell (μ : Measure X) [IsFiniteMeasure μ] (n : ℕ)
    {σ d₀ a : ℝ} (hσ : 0 < σ) (hd₀ : 0 < d₀) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hpos : ∀ x, 0 < densityRadius μ n σ d₀ x) :
    (⋃ p : ℕ × ℕ, volumeCostCell μ n σ d₀ a p) =
      {x | densityRadius μ n σ d₀ x < d₀ / 4} := by
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp⟩ := mem_iUnion.1 hx
    exact hp.1.2
  · intro hx
    obtain ⟨j, hjlo, hjhi⟩ := exists_volumeDyadic_band (hpos x) hx
    let r := volumeDyadicRadius (d₀ / 4) j
    have hr : 0 < r := volumeDyadicRadius_pos (by positivity) j
    have hrd : r ≤ d₀ / 4 := volumeDyadicRadius_le_start (by positivity) j
    obtain ⟨k, _, hnext, hprev⟩ := exists_density_volume_shell μ x hσ hd₀ hr ha ha₁
      hjlo hjhi (by linarith)
    exact mem_iUnion.2 ⟨(j, k), ⟨⟨⟨hjlo, hjhi⟩, hx⟩, hnext, hprev⟩⟩

/-- Density window receiving contributions from one center cell. -/
noncomputable def volumeDensityWindow (μ : Measure X) (n : ℕ) (σ d₀ a A : ℝ)
    (j k : ℕ) : Set X :=
  let r := volumeDyadicRadius (d₀ / 4) j
  {y | r / ((1 + A * a) * ((2 : ℝ) ^ (k + 1)) ^ (n + 1)) ≤ densityRadius μ n σ d₀ y ∧
    densityRadius μ n σ d₀ y ≤ (A * 5 ^ n) * r}

theorem measurableSet_volumeDensityWindow [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (n : ℕ) {σ d₀ a A ε : ℝ}
    (hσ : 0 ≤ σ) (hd₀ : 0 ≤ d₀) (hε : 0 < ε)
    (hmin : ∀ x, ε ≤ densityRadius μ n σ d₀ x) (j k : ℕ) :
    MeasurableSet (volumeDensityWindow μ n σ d₀ a A j k) := by
  have hρ := measurable_densityRadius_for_volume μ n hσ hd₀ hε hmin
  exact (measurableSet_le measurable_const hρ).inter (measurableSet_le hρ measurable_const)

theorem volumeCostCell_mass_lower (μ : Measure X) [IsFiniteMeasure μ]
    (n j k : ℕ) {σ d₀ a : ℝ} {x : X} (hσ : 0 < σ) (hd₀ : 0 < d₀) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hx : x ∈ volumeCostCell μ n σ d₀ a (j, k)) :
    let r := volumeDyadicRadius (d₀ / 4) j
    (2 : ℝ) ^ k * (a * σ * r ^ (n - 1)) ≤ μ.real (closedBall x (volumeShellRadius r k)) := by
  dsimp only
  let r := volumeDyadicRadius (d₀ / 4) j
  have hr : 0 < r := volumeDyadicRadius_pos (by positivity) j
  have hrd : r ≤ d₀ / 4 := volumeDyadicRadius_le_start (by positivity) j
  obtain ⟨l, hlo, hhi, hprev⟩ := exists_density_volume_shell μ x hσ hd₀ hr ha ha₁
    hx.1.1.1 hx.1.1.2 (by linarith)
  have hl : l = k := by
    by_contra hne
    exact (Set.disjoint_left.1 (firstVolumeShellCell_pairwiseDisjoint μ _ _ hne))
      ⟨hhi, hprev⟩ hx.2
  simpa only [hl] using hlo

theorem volumeCostCell_incidence_localized [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (n j k : ℕ) {σ d₀ a A : ℝ} {x y : X}
    (hn : 0 < n) (hσ : 0 < σ) (hd₀ : 0 < d₀) (ha : 0 ≤ a) (hA : 1 ≤ A)
    (hmon : RadialMassGrowth μ n d₀ A) (hx : x ∈ volumeCostCell μ n σ d₀ a (j, k))
    (hy : y ∈ closedBall x (volumeShellRadius (volumeDyadicRadius (d₀ / 4) j) k)) :
    y ∈ volumeDensityWindow μ n σ d₀ a A j k := by
  let r := volumeDyadicRadius (d₀ / 4) j
  have hr : 0 < r := volumeDyadicRadius_pos (by positivity) j
  have hrd : r ≤ d₀ / 4 := volumeDyadicRadius_le_start (by positivity) j
  exact ⟨densityRadius_lower_in_volume_shell μ n k hn hσ (by linarith) ha hr
      (by linarith) hmon hy hx.2.1,
    densityRadius_upper_in_volume_shell μ n k hn hσ hd₀ hr hA hmon
      hx.1.1.1 hx.1.1.2 (by linarith) hy⟩

end YauGap.Sampling
