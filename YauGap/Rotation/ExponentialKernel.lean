module

public import YauGap.Rotation.ExponentialAngular
public import YauGap.Rotation.ExponentialDimension

@[expose] public section

open MeasureTheory Metric Set NormedSpace
open scoped InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F]

/-- The exponential-coordinate angular comparison at the exact boundary scale of
Lemma 5.1, from the distance and Haar density estimates in the coordinate chart. -/
theorem angular_kernel_of_stabilizer_coordinates (n : ℕ)
    (b : OrthonormalBasis (Fin (n + 2)) ℝ F) (hF : 3 < Module.finrank ℝ F)
    {u z : F} (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) (hyz : ⟪z, b 0⟫_ℝ = 0)
    {l t c C a bρ : ℝ} (hl : 0 ≤ l) (hlt : l < t)
    (hc : 0 < c) (hcC : c ≤ C) (ha : 0 < a)
    (hsmall : 64 * t ^ 2 ≤ C * (1 / 4 : ℝ) ^ fiberDim n)
    (hlarge : 4 * t ^ 2 ≤ c)
    {dom : Set (stabilizerCoordinates b (b 0))} {q ρ : stabilizerCoordinates b (b 0) → ℝ}
    (hdom : closedBall 0 (√(t ^ 2 - l ^ 2) / √C) ⊆ dom)
    (hq : ∀ x ∈ dom, l ^ 2 + c * ‖x‖ ^ 2 ≤ q x ∧ q x ≤ l ^ 2 + C * ‖x‖ ^ 2)
    (hs : MeasurableSet {x ∈ dom | q x ≤ t ^ 2})
    (hρ : IntegrableOn ρ {x ∈ dom | q x ≤ t ^ 2})
    (hbds : ∀ x ∈ {x ∈ dom | q x ≤ t ^ 2}, a ≤ ρ x ∧ ρ x ≤ bρ) :
    let s := {x ∈ dom | q x ≤ t ^ 2}
    let θsq := 1 - ⟪u, z⟫_ℝ ^ 2
    let avg := (∫ x in s, ρ x * (1 - ⟪u, exp (stabilizerOperator b (b 0) x) z⟫_ℝ ^ 2)) /
      (∫ x in s, ρ x)
    let weight := a / (bρ * (√C / √c) ^ fiberDim n)
    let term := θsq + t ^ 2 * (1 - l / t)
    weight * min (1 / 2) ((1 / 4 : ℝ) ^ fiberDim n / (16 * C)) * term ≤ avg ∧
      avg ≤ max 2 (16 / c) * term := by
  dsimp only
  let R := √(t ^ 2 - l ^ 2)
  let r := R / √C
  let κ := √C / √c
  let θsq := 1 - ⟪u, z⟫_ℝ ^ 2
  let τ := t ^ 2 * (1 - l / t)
  let δ := (1 / 4 : ℝ) ^ fiberDim n
  let ω := a / (bρ * κ ^ fiberDim n)
  have hC : 0 < C := hc.trans_le hcC
  have hC' := Real.sqrt_pos_of_pos hC
  have hc' := Real.sqrt_pos_of_pos hc
  have hR₀ : 0 < t ^ 2 - l ^ 2 := by
    have h := pow_lt_pow_left₀ hlt hl (show 2 ≠ 0 by decide)
    linarith
  have hR : 0 < R := Real.sqrt_pos_of_pos hR₀
  have hr : 0 < r := div_pos hR hC'
  have hκ : 1 ≤ κ := (one_le_div hc').mpr (Real.sqrt_le_sqrt hcC)
  have hκr : κ * r = R / √c := by
    change (√C / √c) * (R / √C) = R / √c
    field_simp
  have hRsq : R ^ 2 = t ^ 2 - l ^ 2 := Real.sq_sqrt hR₀.le
  have hsqC : r ^ 2 = (t ^ 2 - l ^ 2) / C := by
    change (R / √C) ^ 2 = _
    rw [div_pow, hRsq, Real.sq_sqrt hC.le]
  have hsqc : (κ * r) ^ 2 = (t ^ 2 - l ^ 2) / c := by
    rw [hκr, div_pow, hRsq, Real.sq_sqrt hc.le]
  have hinner := section_inclusions hl hlt hc hC hdom hq
  have hsmall' : 4 * r ^ 2 ≤ (1 / 4 : ℝ) ^
      Module.finrank ℝ (stabilizerCoordinates b (b 0)) / 16 := by
    rw [finrank_stabilizerCoordinates_first_axis, hsqC]
    have ht₁ : (t ^ 2 - l ^ 2) / C ≤ (t ^ 2) / C :=
      div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) hC.le
    have ht₂ : (64 * t ^ 2) / C ≤ δ :=
      (div_le_iff₀ hC).mpr (hsmall.trans_eq (mul_comm _ _))
    rw [mul_div_assoc] at ht₂
    linarith
  have hlarge' : 2 * (κ * r) ≤ 1 := by
    have hsq : (κ * r) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [hsqc]
      apply (div_le_iff₀ hc).mpr
      linarith [hlarge, sq_nonneg l]
    have hk := le_of_pow_le_pow_left₀ two_ne_zero (by norm_num : (0 : ℝ) ≤ 1 / 2) hsq
    linarith
  have hAng := angular_average_stabilizer_exp b hF hu hz hyz hr hκ ha hsmall' hlarge'
    hs hinner.1 (by rw [hκr]; exact hinner.2) hρ hbds
  dsimp only at hAng
  rw [finrank_stabilizerCoordinates_first_axis] at hAng
  have hθ : 0 ≤ θsq := by
    change 0 ≤ 1 - ⟪u, z⟫_ℝ ^ 2
    rw [← angular_sq_eq hu hz]
    positivity
  have hτ : 0 ≤ τ := by
    have ht : 0 < t := hl.trans_lt hlt
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ((div_lt_one ht).2 hlt).le)
  have hRτ := fiber_radius_sq_bounds hl hlt
  have hbρ : 0 < bρ := by
    have h0 := hbds 0 (hinner.1 (mem_closedBall_self hr.le))
    exact ha.trans_le (h0.1.trans h0.2)
  have hω : 0 ≤ ω := by dsimp [ω]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hCδ : δ / (16 * C) * τ ≤ δ * r ^ 2 / 16 := by
    rw [hsqC]
    calc
      _ ≤ δ / (16 * C) * (t ^ 2 - l ^ 2) :=
        mul_le_mul_of_nonneg_left hRτ.1 (by positivity)
      _ = _ := by ring
  have hcτ : 8 * (κ * r) ^ 2 ≤ (16 / c) * τ := by
    rw [hsqc]
    calc
      _ = (8 / c) * (t ^ 2 - l ^ 2) := by ring
      _ ≤ (8 / c) * (2 * τ) := mul_le_mul_of_nonneg_left hRτ.2 (by positivity)
      _ = _ := by ring
  constructor
  · refine le_trans ?_ hAng.1
    change ω * min (1 / 2) (δ / (16 * C)) * (θsq + τ) ≤
      ω * (θsq / 2 + δ * r ^ 2 / 16)
    rw [mul_assoc, mul_add]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hω
    · simpa only [one_div, inv_mul_eq_div] using
        mul_le_mul_of_nonneg_right (min_le_left (1 / 2 : ℝ) (δ / (16 * C))) hθ
    · exact (mul_le_mul_of_nonneg_right (min_le_right (1 / 2 : ℝ) (δ / (16 * C))) hτ).trans hCδ
  · refine hAng.2.trans ?_
    change 2 * θsq + 8 * (κ * r) ^ 2 ≤ max 2 (16 / c) * (θsq + τ)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hθ)
      (hcτ.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hτ))

end

end YauGap.Rotation
