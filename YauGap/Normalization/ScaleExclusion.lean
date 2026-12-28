module

public import YauGap.Normalization.Tail

/-! # Amplitudes with too large a rescaled normal parameter carry vanishing weight -/

@[expose] public noncomputable section

open scoped BigOperators ENNReal MeasureTheory Topology
open Filter Function MeasureTheory Set

namespace YauGap.Normalization

variable {X : Type*} [MeasurableSpace X]

def largeScaleBands (τ : Measure X) (u : X → ℝ) (s ε : ℝ) : Set ℤ :=
  {j | 0 < amplitudeWeight τ u j ∧
    ε < selectedScale s (amplitude j) (amplitudeWeight τ u j)}

def scaledSquaredTail (τ : Measure X) (u : X → ℝ) (s δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in {x | δ < Real.sqrt s * |u x|}, ENNReal.ofReal ((u x)^2) ∂τ

theorem ofReal_amplitudeWeight {τ : Measure X} {u : X → ℝ}
    (hu₂ : Integrable (fun x => (u x)^2) τ) (j : ℤ) :
    ENNReal.ofReal (amplitudeWeight τ u j) =
      ∫⁻ x in amplitudeBand u j, ENNReal.ofReal ((u x)^2) ∂τ :=
  ofReal_integral_eq_lintegral_ofReal hu₂.integrableOn (ae_of_all _ (fun x => sq_nonneg _))

/-- The exceptional mass splits into a large-value tail and a geometric sum
of the squared amplitudes at small values. -/
theorem largeScaleBands_weight_le (τ : Measure X) {u : X → ℝ}
    (hu : Measurable u) (hu₂ : Integrable (fun x => (u x)^2) τ)
    {s ε δ : ℝ} (hs : 0 < s) (hε : 0 < ε) (hδ : 0 < δ) :
    let B := largeScaleBands τ u s ε
    (∑' j : B, ENNReal.ofReal (amplitudeWeight τ u j.1)) ≤
      scaledSquaredTail τ u s δ + ENNReal.ofReal (dyadicTailConstant 2 * δ^2 / ε) := by
  classical
  let B := largeScaleBands τ u s ε
  let q := amplitudeWeight τ u
  let R := δ / Real.sqrt s
  have hR : 0 < R := div_pos hδ (Real.sqrt_pos.mpr hs)
  let high : Set ℤ := {j | R < amplitude j}
  let low : Set ℤ := {j | amplitude j ≤ R}
  have hsplit : B = (B ∩ high) ∪ (B ∩ low) := by
    ext j
    constructor
    · intro hj
      rcases le_or_gt (amplitude j) R with h | h
      · exact Or.inr ⟨hj,h⟩
      · exact Or.inl ⟨hj,h⟩
    · exact fun hj => hj.elim And.left And.left
  have hHi : (∑' j : (B ∩ high : Set ℤ), ENNReal.ofReal (q j.1)) ≤ scaledSquaredTail τ u s δ := by
    simp only [q, ofReal_amplitudeWeight hu₂]
    have hdis : Pairwise (Disjoint on (fun j : (B ∩ high : Set ℤ) =>
        amplitudeBand u j.1)) :=
      (amplitudeBand_pairwiseDisjoint u).comp_of_injective Subtype.val_injective
    rw [← lintegral_iUnion (fun j : (B ∩ high : Set ℤ) => measurableSet_amplitudeBand hu j.1)
      hdis]
    apply lintegral_mono_set
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    have hr : R < amplitude j := j.2.2
    have hx' : δ / Real.sqrt s < |u x| := hr.trans_le hj.1
    have hs' : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    exact (div_lt_iff₀ hs').mp hx' |>.trans_eq (mul_comm _ _)
  have hLo : (∑' j : (B ∩ low : Set ℤ), ENNReal.ofReal (q j.1)) ≤
      ENNReal.ofReal (dyadicTailConstant 2 * δ^2 / ε) := by
    let a := ENNReal.ofReal (s/ε)
    have hpoint (j : (B ∩ low : Set ℤ)) : ENNReal.ofReal (q j.1) ≤
        a * ENNReal.ofReal ((amplitude j.1)^(2:ℝ)) := by
      have hq : 0 < q j.1 := j.2.1.1
      have hj : ε < s*(amplitude j.1)^2/(q j.1) := j.2.1.2
      rw [← ENNReal.ofReal_mul (div_nonneg hs.le hε.le), Real.rpow_two]
      apply ENNReal.ofReal_le_ofReal
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hε).mpr (by
        have h := (lt_div_iff₀ hq).mp hj
        nlinarith)
    let e : (B ∩ low : Set ℤ) → low := fun j => ⟨j.1,j.2.2⟩
    have he : Injective e := fun i j h => Subtype.ext (congrArg (fun x : low => (x:ℤ)) h)
    refine (tsum_le_tsum hpoint).trans ?_
    rw [ENNReal.tsum_mul_left]
    have hg := (tsum_comp_le_tsum_of_injective he
      (fun j : low => ENNReal.ofReal ((amplitude j.1)^(2:ℝ)))).trans
        (tsum_dyadic_amplitude_le (by norm_num : (0:ℝ)<2) hR)
    refine (mul_le_mul_of_nonneg_left hg zero_le).trans_eq ?_
    unfold a R
    rw [← ENNReal.ofReal_mul (div_nonneg hs.le hε.le), Real.rpow_two, div_pow, Real.sq_sqrt hs.le]
    congr 1
    field_simp
  change (∑' j : B, ENNReal.ofReal (q j.1)) ≤ _
  rw [hsplit]
  exact (tsum_union_le (fun j => ENNReal.ofReal (q j)) (B ∩ high) (B ∩ low)).trans
    (add_le_add hHi hLo)

/-- Smallness of all positive scaled-value tails forces the exceptional bin
weight to go to zero at every fixed scale threshold. -/
theorem tendsto_largeScaleBands_weight {τ : ℕ → Measure X} {u : ℕ → X → ℝ}
    {s : ℕ → ℝ} (hs : ∀ i, 0 < s i)
    (hu : ∀ i, Measurable (u i)) (hu₂ : ∀ i, Integrable (fun x => (u i x)^2) (τ i))
    (htail : ∀ δ > 0, Tendsto (fun i => scaledSquaredTail (τ i) (u i) (s i) δ) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => ∑' j : largeScaleBands (τ i) (u i) (s i) ε,
      ENNReal.ofReal (amplitudeWeight (τ i) (u i) j.1)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  obtain ⟨b,hb,hbη⟩ : ∃ b : ℝ, 0 < b ∧ ENNReal.ofReal (2*b) < η := by
    by_cases hηtop : η = ⊤
    · exact ⟨1,zero_lt_one, by rw [hηtop]; exact ENNReal.ofReal_lt_top⟩
    · have ha : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
      refine ⟨η.toReal/4,by positivity,?_⟩
      exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
        (show 2*(η.toReal/4) < η.toReal by linarith)).trans_eq
          (ENNReal.ofReal_toReal hηtop)
  let C := dyadicTailConstant 2
  have hC : 0 < C := dyadicTailConstant_pos (by norm_num)
  let δ := Real.sqrt (b*ε/C)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδEq : C*δ^2/ε = b := by
    dsimp only [δ]
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (htail δ hδ) (ENNReal.ofReal b)
    (ENNReal.ofReal_pos.mpr hb)] with i hi
  have hh := (largeScaleBands_weight_le (τ i) (hu i) (hu₂ i) (hs i) hε hδ)
  change _ ≤ scaledSquaredTail (τ i) (u i) (s i) δ +
    ENNReal.ofReal (C*δ^2/ε) at hh
  rw [hδEq] at hh
  refine hh.trans ((add_le_add_left hi _).trans ?_)
  rw [← ENNReal.ofReal_add hb.le hb.le, ← two_mul]
  exact hbη.le

end YauGap.Normalization
