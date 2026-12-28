module

public import YauGap.Rotation.ProjectorDuality
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open Finset MeasureTheory Set
open scoped Classical

namespace YauGap.Rotation

noncomputable section

variable {X W ι : Type*} [MeasurableSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [MeasurableSpace X] in
/-- At a point, only the fields supported in the patches containing that point
contribute to the squared norm of their linear combination. -/
theorem projector_overlap_pointwise (I : Finset ι) (S : ι → Set X) (Y : ι → X → W)
    (a : ι → ℝ) (N : ℕ)
    (hS : ∀ i ∈ I, ∀ x ∉ S i, Y i x = 0) (x : X)
    (hN : (I.filter fun i ↦ x ∈ S i).card ≤ N) :
    ‖∑ i ∈ I, a i • Y i x‖ ^ 2 ≤ (N : ℝ) * ∑ i ∈ I, a i ^ 2 * ‖Y i x‖ ^ 2 := by
  classical
  let J := I.filter fun i ↦ x ∈ S i
  have hJ : J ⊆ I := Finset.filter_subset _ _
  have he : (∑ i ∈ J, a i • Y i x) = ∑ i ∈ I, a i • Y i x := by
    apply Finset.sum_subset hJ
    intro i hi hn
    have hni : x ∉ S i := fun h ↦ hn (Finset.mem_filter.mpr ⟨hi, h⟩)
    rw [hS i hi x hni, smul_zero]
  let w (i : ι) := ‖a i‖ * ‖Y i x‖
  have hw : ‖∑ i ∈ J, a i • Y i x‖ ≤ ∑ i ∈ J, w i := by
    simpa only [norm_smul, w] using norm_sum_le J (fun i ↦ a i • Y i x)
  have hC : (∑ i ∈ J, w i) ^ 2 ≤ (J.card : ℝ) * ∑ i ∈ J, a i ^ 2 * ‖Y i x‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq J (fun _ ↦ (1 : ℝ)) w
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      w, mul_pow, Real.norm_eq_abs, sq_abs] using h
  have hSum : ∑ i ∈ J, a i ^ 2 * ‖Y i x‖ ^ 2 ≤ ∑ i ∈ I, a i ^ 2 * ‖Y i x‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hJ fun i _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hN' : (J.card : ℝ) ≤ N := by exact_mod_cast hN
  rw [← he]
  exact ((pow_le_pow_left₀ (norm_nonneg _) hw 2).trans hC).trans <|
    mul_le_mul hN' hSum (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)

/-- A finite patch family with bounded overlap controls the volume L² norm of a
linear combination by the sum of the weighted patch L² energies. -/
theorem projector_overlap_energy (I : Finset ι) (S : ι → Set X) (Y : ι → X → W)
    (a : ι → ℝ) (N : ℕ) {μ : Measure X}
    (hY : ∀ i ∈ I, MemLp (Y i) 2 μ)
    (hS : ∀ i ∈ I, ∀ x ∉ S i, Y i x = 0)
    (hN : ∀ x : X, (I.filter fun i ↦ x ∈ S i).card ≤ N) :
    (∫ x, ‖∑ i ∈ I, a i • Y i x‖ ^ 2 ∂μ) ≤
      (N : ℝ) * ∑ i ∈ I, a i ^ 2 * ∫ x, ‖Y i x‖ ^ 2 ∂μ := by
  classical
  have hEnergy (i : ι) (hi : i ∈ I) : Integrable (fun x ↦ a i ^ 2 * ‖Y i x‖ ^ 2) μ :=
    ((hY i hi).integrable_norm_pow (by decide)).const_mul _
  have hW : MemLp (fun x ↦ ∑ i ∈ I, a i • Y i x) 2 μ := by
    have h := memLp_finsetSum (μ := μ) (p := 2) I (fun i hi ↦ (hY i hi).const_smul (a i))
    exact h
  calc
    _ ≤ ∫ x, (N : ℝ) * ∑ i ∈ I, a i ^ 2 * ‖Y i x‖ ^ 2 ∂μ :=
      integral_mono (hW.integrable_norm_pow (by decide))
        ((integrable_finsetSum I hEnergy).const_mul _)
        (fun x ↦ projector_overlap_pointwise I S Y a N hS x (hN x))
    _ = _ := by
      rw [integral_const_mul, integral_finsetSum I hEnergy]
      simp only [integral_const_mul]


variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A first-order distribution acting continuously on the volume L² test and
gradient pair has an ℓ² bound on supported tests with bounded patch overlap. -/
theorem projector_firstOrder_pairing_budget (I : Finset ι) (S : ι → Set X)
    (Y : ι → X → W) (D : ι → X → V) (N : ℕ) {μ : Measure X}
    (L : ((X → W) × (X → V)) →ₗ[ℝ] ℝ) {C C₀ C₁ : ℝ}
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hL : ∀ f g, MemLp f 2 μ → MemLp g 2 μ →
      |L (f, g)| ≤ C * √((∫ x, ‖f x‖ ^ 2 ∂μ) + ∫ x, ‖g x‖ ^ 2 ∂μ))
    (hY : ∀ i ∈ I, MemLp (Y i) 2 μ) (hD : ∀ i ∈ I, MemLp (D i) 2 μ)
    (hYS : ∀ i ∈ I, ∀ x ∉ S i, Y i x = 0) (hDS : ∀ i ∈ I, ∀ x ∉ S i, D i x = 0)
    (hN : ∀ x : X, (I.filter fun i ↦ x ∈ S i).card ≤ N)
    (hY₀ : ∀ i ∈ I, (∫ x, ‖Y i x‖ ^ 2 ∂μ) ≤ C₀)
    (hD₀ : ∀ i ∈ I, (∫ x, ‖D i x‖ ^ 2 ∂μ) ≤ C₁) :
    ∑ i ∈ I, |L (Y i, D i)| ^ 2 ≤ C ^ 2 * (N : ℝ) * (C₀ + C₁) := by
  have hb : 0 ≤ (N : ℝ) * (C₀ + C₁) := by positivity
  have h := sum_sq_pairings_le I (fun i ↦ (Y i, D i)) L
    (ε := C * √((N : ℝ) * (C₀ + C₁))) (by
      intro a ha
      let f (x : X) := ∑ i ∈ I, a i • Y i x
      let g (x : X) := ∑ i ∈ I, a i • D i x
      have hf : MemLp f 2 μ := memLp_finsetSum I (fun i hi ↦ (hY i hi).const_smul (a i))
      have hg : MemLp g 2 μ := memLp_finsetSum I (fun i hi ↦ (hD i hi).const_smul (a i))
      have hYbd : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ (N : ℝ) * C₀ := by
        refine (projector_overlap_energy I S Y a N hY hYS hN).trans ?_
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _ ≤ ∑ i ∈ I, a i ^ 2 * C₀ := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (hY₀ i hi) (sq_nonneg _)
          _ = (∑ i ∈ I, a i ^ 2) * C₀ := by rw [Finset.sum_mul]
          _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha hC₀
      have hDbd : (∫ x, ‖g x‖ ^ 2 ∂μ) ≤ (N : ℝ) * C₁ := by
        refine (projector_overlap_energy I S D a N hD hDS hN).trans ?_
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc
          _ ≤ ∑ i ∈ I, a i ^ 2 * C₁ := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (hD₀ i hi) (sq_nonneg _)
          _ = (∑ i ∈ I, a i ^ 2) * C₁ := by rw [Finset.sum_mul]
          _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha hC₁
      have hSum : (∑ i ∈ I, a i • (Y i, D i)) = (f, g) := by
        apply Prod.ext
        · change AddMonoidHom.fst (X → W) (X → V) (∑ i ∈ I, a i • (Y i, D i)) = f
          rw [map_sum]
          funext x
          rw [Finset.sum_apply]
          rfl
        · change AddMonoidHom.snd (X → W) (X → V) (∑ i ∈ I, a i • (Y i, D i)) = g
          rw [map_sum]
          funext x
          rw [Finset.sum_apply]
          rfl
      rw [hSum]
      refine (hL f g hf hg).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC)
      rw [mul_add]
      exact add_le_add hYbd hDbd)
  rw [mul_pow, Real.sq_sqrt hb, ← mul_assoc] at h
  simpa only [sq_abs] using h

end

end YauGap.Rotation
