module

public import YauGap.Rotation.ProjectorSurfaceError

@[expose] public section

open Filter MeasureTheory Finset Set
open scoped ENNReal InnerProductSpace Classical

namespace YauGap.Rotation

noncomputable section

variable {X W β : Type*} [MeasurableSpace X] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Good-patch mean coefficient formed with the actual partition weights. -/
def projectorMeanField (G : Finset β) (χ : β → X → ℝ) (m : β → ℝ) (x : X) : ℝ :=
  ∑ B ∈ G, χ B x * m B

/-- The total partition weight on the discarded patches. -/
def projectorDiscardedWeight (I G : Finset β) (χ : β → X → ℝ) (x : X) : ℝ :=
  ∑ B ∈ I \ G, χ B x

/-- The projector entry error on the retained part of the partition. -/
def projectorVariationField (G : Finset β) (χ : β → X → ℝ) (m : β → ℝ)
    (P : X → ℝ) (x : X) : ℝ :=
  ∑ B ∈ G, χ B x * (P x - m B)

omit [MeasurableSpace X] in
theorem projectorDiscardedWeight_bounds (I G : Finset β) (χ : β → X → ℝ)
    (hχ₀ : ∀ B ∈ I, ∀ x, 0 ≤ χ B x)
    (hχ₁ : ∀ x, ∑ B ∈ I, χ B x ≤ 1) (x : X) :
    0 ≤ projectorDiscardedWeight I G χ x ∧ projectorDiscardedWeight I G χ x ≤ 1 := by
  unfold projectorDiscardedWeight
  exact ⟨Finset.sum_nonneg (fun B hB ↦ hχ₀ B (Finset.mem_sdiff.mp hB).1 x),
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun B hB _ ↦ hχ₀ B hB x)).trans (hχ₁ x)⟩

private theorem projector_weighted_scalar_abs_le (G : Finset β) {χ a : β → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hχ : ∀ i ∈ G, 0 ≤ χ i) (ha : ∀ i ∈ G, |a i| ≤ B)
    (hSum : ∑ i ∈ G, χ i ≤ 1) : |∑ i ∈ G, χ i * a i| ≤ B := by
  calc
    _ ≤ ∑ i ∈ G, |χ i * a i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ G, χ i * |a i| := by
      exact Finset.sum_congr rfl (fun i hi ↦ by rw [abs_mul, abs_of_nonneg (hχ i hi)])
    _ ≤ ∑ i ∈ G, χ i * B := Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (ha i hi) (hχ i hi)
    _ = _ := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_of_le_one_left hB hSum

/-- The integral decomposition in the variable-projector removal argument.
It splits the actual pairing into smoothing error, retained-patch variation,
discarded-patch pairing and the smooth mean-coefficient pairing. -/
theorem projector_pairing_split {μ : Measure X} (I G : Finset β) (hGI : G ⊆ I)
    (χ : β → X → ℝ) (m : β → ℝ) (P : X → ℝ) (V Y Z : X → W) {B : ℝ} (hB : 0 ≤ B)
    (hχ : ∀ i ∈ I, Measurable (χ i)) (hP : Measurable P)
    (hχ₀ : ∀ i ∈ I, ∀ x, 0 ≤ χ i x) (hχ₁ : ∀ x, ∑ i ∈ I, χ i x ≤ 1)
    (hPartition : ∀ x, Z x ≠ 0 → ∑ i ∈ I, χ i x = 1)
    (hPm : ∀ x, |P x| ≤ B) (hm : ∀ i ∈ G, |m i| ≤ B)
    (hV : MemLp V 2 μ) (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) :
    (∫ x, P x * ⟪V x, Y x⟫_ℝ ∂μ) =
      (∫ x, P x * ⟪V x, Y x - Z x⟫_ℝ ∂μ) +
      (∫ x, projectorVariationField G χ m P x * ⟪V x, Z x⟫_ℝ ∂μ) +
      (∫ x, (projectorDiscardedWeight I G χ x * P x) * ⟪V x, Z x⟫_ℝ ∂μ) +
      (∫ x, projectorMeanField G χ m x * ⟪V x, Z x⟫_ℝ ∂μ) := by
  let a := projectorMeanField G χ m
  let e := projectorVariationField G χ m P
  let d := projectorDiscardedWeight I G χ
  let U : X → W := fun x ↦ Y x - Z x
  have hSub : ∀ x, ∑ i ∈ G, χ i x ≤ 1 := by
    intro x
    exact (Finset.sum_le_sum_of_subset_of_nonneg hGI
      (fun i hi _ ↦ hχ₀ i hi x)).trans (hχ₁ x)
  have ha : Measurable a :=
    Finset.measurable_fun_sum _ (fun i hi ↦ (hχ i (hGI hi)).mul measurable_const)
  have he : Measurable e :=
    Finset.measurable_fun_sum _ (fun i hi ↦ (hχ i (hGI hi)).mul (hP.sub measurable_const))
  have hd : Measurable d :=
    Finset.measurable_fun_sum _ (fun i hi ↦ hχ i (Finset.mem_sdiff.mp hi).1)
  have haB (x : X) : |a x| ≤ B :=
    projector_weighted_scalar_abs_le G hB (fun i hi ↦ hχ₀ i (hGI hi) x) hm (hSub x)
  have heB (x : X) : |e x| ≤ 2 * B :=
    projector_weighted_scalar_abs_le G (by positivity) (fun i hi ↦ hχ₀ i (hGI hi) x)
      (fun i hi ↦ (abs_sub (P x) (m i)).trans ((add_le_add (hPm x) (hm i hi)).trans_eq (by ring)))
      (hSub x)
  have hdB (x : X) : |d x * P x| ≤ B := by
    obtain ⟨hd₀, hd₁⟩ := projectorDiscardedWeight_bounds I G χ hχ₀ hχ₁ x
    rw [abs_mul, abs_of_nonneg hd₀]
    exact (mul_le_mul_of_nonneg_left (hPm x) hd₀).trans (mul_le_of_le_one_left hB hd₁)
  have hAInt := projector_bounded_pairing_integrable hV hZ ha.aestronglyMeasurable
    (Eventually.of_forall haB)
  have hEInt := projector_bounded_pairing_integrable hV hZ he.aestronglyMeasurable
    (Eventually.of_forall heB)
  have hDInt : Integrable (fun x ↦ d x * P x * ⟪V x, Z x⟫_ℝ) μ := projector_bounded_pairing_integrable hV hZ (hd.mul hP).aestronglyMeasurable
    (Eventually.of_forall hdB)
  have hUInt : Integrable (fun x ↦ P x * ⟪V x, U x⟫_ℝ) μ := projector_bounded_pairing_integrable hV (hY.sub hZ) hP.aestronglyMeasurable
    (Eventually.of_forall hPm)
  have hpoint (x : X) :
      P x * ⟪V x, Y x⟫_ℝ =
        P x * ⟪V x, U x⟫_ℝ + e x * ⟪V x, Z x⟫_ℝ +
          (d x * P x) * ⟪V x, Z x⟫_ℝ + a x * ⟪V x, Z x⟫_ℝ := by
    by_cases hx : Z x = 0
    · simp [U, hx]
    · have hp := hPartition x hx
      have hSplit : d x + (∑ i ∈ G, χ i x) = 1 :=
        (Finset.sum_sdiff (f := fun i ↦ χ i x) hGI).trans hp
      have hE : e x + a x = P x * ∑ i ∈ G, χ i x := by
        unfold e a projectorVariationField projectorMeanField
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hA : e x + d x * P x + a x = P x := by
        calc
          _ = (e x + a x) + d x * P x := by ring
          _ = P x * (d x + ∑ i ∈ G, χ i x) := by rw [hE]; ring
          _ = _ := by rw [hSplit, mul_one]
      simp only [U, inner_sub_right]
      calc
        _ = P x * (⟪V x, Y x⟫_ℝ - ⟪V x, Z x⟫_ℝ) +
            (e x + d x * P x + a x) * ⟪V x, Z x⟫_ℝ := by rw [hA]; ring
        _ = _ := by ring
  change _ = (∫ x, P x * ⟪V x, U x⟫_ℝ ∂μ) + (∫ x, e x * ⟪V x, Z x⟫_ℝ ∂μ) +
    (∫ x, d x * P x * ⟪V x, Z x⟫_ℝ ∂μ) + ∫ x, a x * ⟪V x, Z x⟫_ℝ ∂μ
  rw [integral_congr_ae (Eventually.of_forall hpoint)]
  exact (integral_add' ((hUInt.add hEInt).add hDInt) hAInt).trans (by
    rw [integral_add' (hUInt.add hEInt) hDInt, integral_add' hUInt hEInt])

end

end YauGap.Rotation
