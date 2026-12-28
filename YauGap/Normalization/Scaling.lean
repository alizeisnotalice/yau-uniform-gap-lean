module

public import YauGap.Normalization.Dyadic

/-! # The simultaneous scaling of area, boundary values and normal parameter -/

@[expose] public noncomputable section

open scoped ENNReal MeasureTheory
open MeasureTheory Set

namespace YauGap.Normalization

variable {X : Type*} [MeasurableSpace X]

def selectedMeasure (τ : Measure X) (a q : ℝ) : Measure X :=
  ENNReal.ofReal (a^2/q) • τ

def selectedScale (s a q : ℝ) : ℝ := s*a^2/q

def scaledValue (u m : X → ℝ) (a ε : ℝ) : X → ℝ := fun x => ε * (u x/a) * m x

theorem selectedScale_pos {s a q : ℝ} (hs : 0 < s) (ha : 0 < a) (hq : 0 < q) :
    0 < selectedScale s a q := by unfold selectedScale; positivity

theorem selectedScale_ratio {s A a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    selectedScale s a q * A / (a^2/q) = s*A := by
  unfold selectedScale
  field_simp [ha.ne', hq.ne']

theorem integral_selectedMeasure (τ : Measure X) {a q : ℝ} (hq : 0 < q) (f : X → ℝ) :
    (∫ x, f x ∂selectedMeasure τ a q) = (a^2/q) * ∫ x, f x ∂τ := by
  rw [selectedMeasure, integral_smul_measure, ENNReal.toReal_ofReal (div_nonneg (sq_nonneg _) hq.le),
    smul_eq_mul]

theorem average_selectedMeasure (τ : Measure X) [IsProbabilityMeasure τ]
    {a q : ℝ} (ha : 0 < a) (hq : 0 < q) (f : X → ℝ) :
    (∫ x, f x ∂selectedMeasure τ a q) / (selectedMeasure τ a q).real univ = ∫ x, f x ∂τ := by
  rw [integral_selectedMeasure τ hq, selectedMeasure, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (by positivity), Measure.real, measure_univ, ENNReal.toReal_one, mul_one,
    mul_div_cancel_left₀ _ (by positivity)]

theorem weighted_squared_selectedMeasure (τ : Measure X) (u m : X → ℝ)
    {a q ε : ℝ} (ha : 0 < a) (hq : 0 < q) (hε : ε^2 = 1) :
    q * (∫ x, (scaledValue u m a ε x)^2 ∂selectedMeasure τ a q) =
      ∫ x, (u x * m x)^2 ∂τ := by
  rw [integral_selectedMeasure τ hq, ← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [scaledValue, mul_pow, div_pow, hε, one_mul]
  field_simp [ha.ne', hq.ne']

/-- Choosing the sign on the central band keeps mass at least one eighth after the
manuscript's simultaneous area and value scaling. -/
theorem exists_sign_central_mass {τ : Measure X} [IsFiniteMeasure τ] {u m : X → ℝ}
    (hu : Measurable u) (hu2 : Integrable (fun x => (u x)^2) τ) (j : ℤ)
    (hq : 0 < amplitudeWeight τ u j) (hm : ∀ x ∈ amplitudeBand u j, m x = 1) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      1/8 ≤ (selectedMeasure τ (amplitude j) (amplitudeWeight τ u j)).real
        {x | scaledValue u m (amplitude j) ε x ∈ Icc (1 : ℝ) 2} := by
  let D := amplitudeBand u j
  let a := amplitude j
  let q := amplitudeWeight τ u j
  let μ := selectedMeasure τ a q
  have ha : 0 < a := amplitude_pos _
  let : IsFiniteMeasure μ := τ.smul_finite ENNReal.ofReal_ne_top
  have hmD : MeasurableSet D := measurableSet_amplitudeBand hu _
  have hD : 1/4 ≤ μ.real D := by
    have he := amplitudeWeight_le_area hu hu2 j
    change q ≤ 4*a^2*τ.real D at he
    change _ ≤ (ENNReal.ofReal (a^2/q) • τ).real D
    rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by positivity), div_mul_eq_mul_div]
    exact (le_div_iff₀ hq).mpr (by linarith)
  let posBand := D ∩ {x | 0 ≤ u x}
  let negBand := D ∩ {x | u x < 0}
  have hdis : Disjoint posBand negBand :=
    Set.disjoint_left.mpr fun x hx hy =>
      (show u x < 0 from hy.2).not_ge (show 0 ≤ u x from hx.2)
  have huD : posBand ∪ negBand = D := by
    ext x
    constructor
    · exact fun h => h.elim And.left And.left
    · intro h
      rcases le_or_gt 0 (u x) with hx | hx
      · exact Or.inl ⟨h,hx⟩
      · exact Or.inr ⟨h,hx⟩
  have hsum : μ.real D = μ.real posBand + μ.real negBand := by
    rw [← huD, measureReal_union hdis (hmD.inter (measurableSet_lt hu measurable_const))]
  have hsg (x : X) (hx : x ∈ D) (ε : ℝ) (he : ε * u x = |u x|) :
      scaledValue u m a ε x ∈ Icc (1:ℝ) 2 := by
    change a ≤ |u x| ∧ |u x| < 2*a at hx
    rw [scaledValue, hm x (show x ∈ amplitudeBand u j from hx), mul_one, ← mul_div_assoc, he]
    exact ⟨(le_div_iff₀ ha).mpr (by simpa using hx.1),
      (div_le_iff₀ ha).mpr hx.2.le⟩
  by_cases hpos : 1/8 ≤ μ.real posBand
  · refine ⟨1, Or.inl rfl, hpos.trans (measureReal_mono ?_)⟩
    exact fun x hx => hsg x hx.1 1 (by simp [abs_of_nonneg (show 0 ≤ u x from hx.2)])
  · refine ⟨-1, Or.inr rfl, (show 1/8 ≤ μ.real negBand by linarith).trans (measureReal_mono ?_)⟩
    exact fun x hx => hsg x hx.1 (-1) (by simp [abs_of_neg (show u x < 0 from hx.2)])

end YauGap.Normalization
