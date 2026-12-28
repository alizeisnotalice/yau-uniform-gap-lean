module

public import YauGap.Rotation.ProjectorPairingSplit

@[expose] public section

open Filter MeasureTheory Finset Set
open scoped ENNReal InnerProductSpace Classical

namespace YauGap.Rotation

noncomputable section

variable {X W ι : Type*} {β : ι → Type*} [MeasurableSpace X] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]

/-- Restrict the error pairing to the intersection of the test support and the
support of its coefficient, while keeping the original local test energy. -/
theorem projector_supported_pairing_sq {μ : Measure X} {V Y : X → W} {b : X → ℝ}
    {S D : Set X} (hV : MemLp V 2 μ) (hY : MemLp Y 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, |b x| ≤ B) (hYS : ∀ x ∉ S, Y x = 0)
    (hbD : ∀ x ∉ D, b x = 0) :
    (∫ x, b x * ⟪V x, Y x⟫_ℝ ∂μ) ^ 2 ≤
      B ^ 2 * (∫ x in S ∩ D, ‖V x‖ ^ 2 ∂μ) * (∫ x in S, ‖Y x‖ ^ 2 ∂μ) := by
  have hEq : (∫ x in S ∩ D, b x * ⟪V x, Y x⟫_ℝ ∂μ) =
      ∫ x, b x * ⟪V x, Y x⟫_ℝ ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      rcases not_and_or.mp hx with hn | hn
      · simp [hYS x hn]
      · simp [hbD x hn])
  rw [← hEq]
  have hW := projector_bounded_pairing_sq (μ := μ.restrict (S ∩ D)) hB (hV.mono_measure Measure.restrict_le_self)
    (hY.mono_measure Measure.restrict_le_self) (Eventually.of_forall hb)
  refine hW.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact integral_mono_measure (Measure.restrict_mono_set _ inter_subset_left)
    (Eventually.of_forall (fun _ ↦ sq_nonneg _))
    ((hY.integrable_norm_pow (by decide)).mono_measure Measure.restrict_le_self)

/-- Finite-scale assembly of the four genuine surface pairings. The two trace
inputs are the squared (L^2) norms of the smoothed test and of its discarded
remainder. The discarded-union energy is charged only inside that union. -/
theorem projector_removal_pairing_budget {μ : Measure X}
    (I : Finset ι) (patches good : ∀ i, Finset (β i))
    (χ : ∀ i, β i → X → ℝ) (m : ∀ i, β i → ℝ)
    (P : X → ℝ) (V : X → W) (Y Z : ι → X → W)
    (S : ι → Set X) (D : Set X) (N : ℕ) {B Q R E EGood EMean : ℝ}
    (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (hP : Measurable P) (hPm : ∀ x, |P x| ≤ B)
    (hV : MemLp V 2 μ) (hY : ∀ i ∈ I, MemLp (Y i) 2 μ) (hZ : ∀ i ∈ I, MemLp (Z i) 2 μ)
    (hS : ∀ i ∈ I, MeasurableSet (S i)) (hD : MeasurableSet D)
    (hN : ∀ x, (I.filter fun i ↦ x ∈ S i).card ≤ N)
    (hYS : ∀ i ∈ I, ∀ x ∉ S i, Y i x = 0) (hZS : ∀ i ∈ I, ∀ x ∉ S i, Z i x = 0)
    (hGI : ∀ i ∈ I, good i ⊆ patches i)
    (hχ : ∀ i ∈ I, ∀ j ∈ patches i, Measurable (χ i j))
    (hχ₀ : ∀ i ∈ I, ∀ j ∈ patches i, ∀ x, 0 ≤ χ i j x)
    (hχ₁ : ∀ i ∈ I, ∀ x, ∑ j ∈ patches i, χ i j x ≤ 1)
    (hPartition : ∀ i ∈ I, ∀ x, Z i x ≠ 0 → ∑ j ∈ patches i, χ i j x = 1)
    (hχD : ∀ i ∈ I, ∀ j ∈ patches i \ good i, ∀ x ∉ D, χ i j x = 0)
    (hm : ∀ i ∈ I, ∀ j ∈ good i, |m i j| ≤ B)
    (hSmooth : ∀ i ∈ I, (∫ x in S i, ‖Y i x - Z i x‖ ^ 2 ∂μ) ≤ Q)
    (hTrace : ∀ i ∈ I, (∫ x in S i, ‖Z i x‖ ^ 2 ∂μ) ≤ R)
    (hEnergy : ∑ i ∈ I, ∫ x in S i, ‖V x‖ ^ 2 ∂μ ≤ E)
    (hVariation : ∑ i ∈ I, (∫ x, projectorVariationField (good i) (χ i) (m i) P x *
      ⟪V x, Z i x⟫_ℝ ∂μ) ^ 2 ≤ EGood)
    (hMean : ∑ i ∈ I, (∫ x, projectorMeanField (good i) (χ i) (m i) x *
      ⟪V x, Z i x⟫_ℝ ∂μ) ^ 2 ≤ EMean) :
    ∑ i ∈ I, (∫ x, P x * ⟪V x, Y i x⟫_ℝ ∂μ) ^ 2 ≤
      4 * (B ^ 2 * Q * E + EGood + B ^ 2 * R * (N : ℝ) *
        (∫ x in D, ‖V x‖ ^ 2 ∂μ) + EMean) := by
  let L (i : ι) := ∫ x, P x * ⟪V x, Y i x⟫_ℝ ∂μ
  let e (i : ι) := ∫ x, P x * ⟪V x, Y i x - Z i x⟫_ℝ ∂μ
  let g (i : ι) := ∫ x, projectorVariationField (good i) (χ i) (m i) P x * ⟪V x, Z i x⟫_ℝ ∂μ
  let d (i : ι) := ∫ x, (projectorDiscardedWeight (patches i) (good i) (χ i) x * P x) *
    ⟪V x, Z i x⟫_ℝ ∂μ
  let m' (i : ι) := ∫ x, projectorMeanField (good i) (χ i) (m i) x * ⟪V x, Z i x⟫_ℝ ∂μ
  have hx (i : ι) (hi : i ∈ I) : L i = e i + g i + d i + m' i :=
    projector_pairing_split (patches i) (good i) (hGI i hi) (χ i) (m i) P V (Y i) (Z i)
      hB (hχ i hi) hP (hχ₀ i hi) (hχ₁ i hi) (hPartition i hi) hPm (hm i hi) hV (hY i hi) (hZ i hi)
  have hSmoothSum : ∑ i ∈ I, e i ^ 2 ≤ B ^ 2 * Q * E := by
    have he (i : ι) (hi : i ∈ I) : e i ^ 2 ≤ B ^ 2 * Q * ∫ x in S i, ‖V x‖ ^ 2 ∂μ := by
      have hh := projector_supported_pairing_sq (S := S i) (D := univ) hV ((hY i hi).sub (hZ i hi))
        hB hPm (fun x hx ↦ by simp [hYS i hi x hx, hZS i hi x hx]) (by simp)
      rw [inter_univ] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (hSmooth i hi)
        (mul_nonneg (sq_nonneg _) (setIntegral_nonneg (hS i hi) fun _ _ ↦ sq_nonneg _))).trans_eq (by ring))
    calc
      _ ≤ ∑ i ∈ I, B ^ 2 * Q * ∫ x in S i, ‖V x‖ ^ 2 ∂μ := Finset.sum_le_sum he
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hEnergy (mul_nonneg (sq_nonneg _) hQ)
  have hDiscardSum : ∑ i ∈ I, d i ^ 2 ≤ B ^ 2 * R * (N : ℝ) * ∫ x in D, ‖V x‖ ^ 2 ∂μ := by
    have h₁ (i : ι) (hi : i ∈ I) :
        d i ^ 2 ≤ B ^ 2 * R * ∫ x in S i ∩ D, ‖V x‖ ^ 2 ∂μ := by
      let f (x : X) := projectorDiscardedWeight (patches i) (good i) (χ i) x * P x
      have hfb (x : X) : |f x| ≤ B := by
        obtain ⟨a, b⟩ := projectorDiscardedWeight_bounds (patches i) (good i) (χ i)
          (hχ₀ i hi) (hχ₁ i hi) x
        unfold f
        rw [abs_mul, abs_of_nonneg a]
        exact (mul_le_mul_of_nonneg_left (hPm x) a).trans (mul_le_of_le_one_left hB b)
      have hfD (x : X) (hx : x ∉ D) : f x = 0 := by
        have hz : ∑ j ∈ patches i \ good i, χ i j x = 0 :=
          Finset.sum_eq_zero (fun j hj ↦ hχD i hi j hj x hx)
        simp [f, projectorDiscardedWeight, hz]
      have hh := projector_supported_pairing_sq (S := S i) (D := D) hV (hZ i hi)
        hB hfb (hZS i hi) hfD
      exact hh.trans ((mul_le_mul_of_nonneg_left (hTrace i hi)
        (mul_nonneg (sq_nonneg _) (setIntegral_nonneg ((hS i hi).inter hD) fun _ _ ↦ sq_nonneg _))).trans_eq
        (by ring))
    calc
      _ ≤ ∑ i ∈ I, B ^ 2 * R * ∫ x in S i ∩ D, ‖V x‖ ^ 2 ∂μ := Finset.sum_le_sum h₁
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (projector_surface_overlap_energy I S D N hV hS hD hN)
          (mul_nonneg (sq_nonneg B) hR)).trans_eq (by ring)
  have hsq (i : ι) (hi : i ∈ I) : L i ^ 2 ≤ 4 * (e i ^ 2 + g i ^ 2 + d i ^ 2 + m' i ^ 2) := by
    rw [hx i hi]
    nlinarith only [sq_nonneg (e i - g i), sq_nonneg (e i - d i), sq_nonneg (e i - m' i),
      sq_nonneg (g i - d i), sq_nonneg (g i - m' i), sq_nonneg (d i - m' i)]
  change (∑ i ∈ I, L i ^ 2) ≤ _
  calc
    _ ≤ ∑ i ∈ I, 4 * (e i ^ 2 + g i ^ 2 + d i ^ 2 + m' i ^ 2) := Finset.sum_le_sum hsq
    _ = 4 * ((∑ i ∈ I, e i ^ 2) + (∑ i ∈ I, g i ^ 2) + (∑ i ∈ I, d i ^ 2) +
        ∑ i ∈ I, m' i ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add (add_le_add hSmoothSum hVariation) hDiscardSum) hMean) (by norm_num)

end

end YauGap.Rotation
