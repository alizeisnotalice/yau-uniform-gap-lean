module

public import YauGap.Limit.RescaledPoissonSequence
public import YauGap.Limit.RescaledSphereDistance
public import YauGap.Limit.RescaledStereoChart

@[expose] public noncomputable section

open scoped ENNReal InnerProductSpace MeasureTheory
open Filter Function InnerProductSpace MeasureTheory Metric Set

namespace YauGap.Limit

open Geometry Harmonic

variable {d n : ℕ} {M : Set (E (n + 2))}

theorem rescaledSphereArea_apply_of_subset {η : Measure (E (n + 2))}
    {Y : E d → E (n + 2)} {Q : E (n + 2) → E d} {K L : Set (E d)} {a : ℝ≥0∞}
    (hQ : Measurable Q) (hL : MeasurableSet L) (hLK : L ⊆ K) (hInv : LeftInverse Q Y) :
    rescaledSphereArea η Y Q K a L = a * η (Y '' L) := by
  rw [rescaledSphereArea, smul_apply, Measure.map_apply hQ hL,
    Measure.restrict_apply (hL.preimage hQ), smul_eq_mul]
  have he : Q ⁻¹' L ∩ Y '' K = Y '' L := by
    ext q
    constructor
    · rintro ⟨hq, ⟨x, hx, rfl⟩⟩
      exact ⟨x, by simpa only [mem_preimage, hInv x] using hq, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simpa only [mem_preimage, hInv x] using hx, ⟨x, hLK hx, rfl⟩⟩
  rw [he]

/-- The physical closed fivefold chord ball lies in the image of the closed sixfold
coordinate ball, with room inside the latter ball's interior. -/
theorem sphericalCoordinateChart_image_closedBall_six_contains_chord_five
    {p : E (n + 2)} (hp : ‖p‖ = 1)
    {A : E d →ₗᵢ[ℝ] E (n + 2)} (hA : ∀ x, ⟪p, A x⟫_ℝ = 0)
    (honto : ∀ z : (ℝ ∙ (-p))ᗮ, ∃ x, A x = z.val)
    {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) (hsmall : (5 * θ * r) ^ 2 ≤ 1) :
    unitSphere n ∩ closedBall p (5 * θ * r) ⊆
      (fun x => sphericalCoordinateChart p A (r • x)) '' closedBall 0 (6 * θ) := by
  intro q hq
  have hqball : ‖q - p‖ ≤ 5 * θ * r := by simpa only [mem_closedBall, dist_eq_norm] using hq.2
  have hqS : ‖q‖ = 1 := hq.1
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) hqball 2).trans hsmall
  have hqO : q ∈ sphericalCoordinateDomain p := by
    change innerSL ℝ (-p) q ≠ 1
    rw [innerSL_apply_apply, inner_neg_left]
    intro h
    rw [norm_sub_sq_real, hp, hqS, ← real_inner_comm q p] at hsq
    nlinarith
  let x := r⁻¹ • sphericalCoordinateInverse p A q
  have hx : sphericalCoordinateChart p A (r • x) = q := by
    dsimp only [x]
    rw [smul_inv_smul₀ hr.ne']
    exact sphericalCoordinateChart_inverse_of_mem_domain hp hA honto hqS hqO
  have hnorm : ‖x‖ < 6 * θ := sphericalCoordinateChart_rescaled_chord_five_to_six hp hA hr hθ hsmall
    (by rw [hx]; exact hqball)
  exact ⟨x, by simpa only [mem_closedBall, dist_zero_right] using hnorm.le, hx⟩

/-- The full outer coordinate window is contained in the corresponding physical
chord ball. -/
theorem sphericalCoordinateChart_image_closedBall_subset_chord
    {p : E (n + 2)} (hp : ‖p‖ = 1)
    {A : E d →ₗᵢ[ℝ] E (n + 2)} (hA : ∀ x, ⟪p, A x⟫_ℝ = 0) {r t : ℝ}
    (hr : 0 < r) (ht : 0 ≤ t) :
    (fun x => sphericalCoordinateChart p A (r • x)) '' closedBall 0 t ⊆ closedBall p (t * r) := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : ‖x‖ ≤ t := by simpa only [mem_closedBall, dist_zero_right] using hx
  rw [mem_closedBall, dist_eq_norm]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg ht hr.le)
  rw [sphericalCoordinateChart_chord_sq hp hA, norm_smul, Real.norm_of_nonneg hr.le]
  refine (div_le_iff₀ (by positivity)).2 ?_
  have h := pow_le_pow_left₀ (mul_nonneg hr.le (norm_nonneg x))
    (mul_le_mul_of_nonneg_left hx' hr.le) 2
  rw [mul_comm t r]
  nlinarith only [h, mul_nonneg (sq_nonneg (r * t)) (sq_nonneg (r * ‖x‖))]

/-- The fivefold physical area lower bound passes to the actual normalized mass of
the compact sixfold coordinate ball. -/
theorem rescaledSphereArea_chord_five_le_closedBall_six
    (hM : Hypersurface M) {p : E (n + 2)} (hp : ‖p‖ = 1)
    {A : E (n + 1) →ₗᵢ[ℝ] E (n + 2)} (hA : ∀ x, ⟪p, A x⟫_ℝ = 0)
    (honto : ∀ z : (ℝ ∙ (-p))ᗮ, ∃ x, A x = z.val)
    {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) (hsmall : (5 * θ * r) ^ 2 ≤ 1)
    (a : ℝ≥0∞) :
    a * surfaceMeasure M (closedBall p (5 * θ * r)) ≤
      rescaledSphereArea (surfaceMeasure M) (fun x => sphericalCoordinateChart p A (r • x))
        (fun q => r⁻¹ • sphericalCoordinateInverse p A q)
        (jointOuterBall n θ) a (closedBall 0 (6 * θ)) := by
  let C := SphereChartWindow.stereographic hp hA honto hr.ne'
  change _ ≤ rescaledSphereArea (surfaceMeasure M) C.point C.coord
    (jointOuterBall n θ) a (closedBall 0 (6 * θ))
  have hSubK : closedBall (0 : E (n + 1)) (6 * θ) ⊆ jointOuterBall n θ :=
    closedBall_subset_closedBall (by linarith)
  rw [rescaledSphereArea_apply_of_subset C.measurable_coord isClosed_closedBall.measurableSet
    hSubK C.coord_point]
  apply mul_le_mul_right
  have hSub := sphericalCoordinateChart_image_closedBall_six_contains_chord_five hp hA honto hr hθ hsmall
  have hB : (closedBall p (5 * θ * r)) ∩ M ⊆ C.point '' closedBall 0 (6 * θ) := by
    intro q hq
    exact hSub ⟨hM.2.2.1 q hq.2, hq.1⟩
  change ((μHE[n] : Measure (E (n + 2))).restrict M) (closedBall p (5 * θ * r)) ≤ _
  rw [Measure.restrict_apply isClosed_closedBall.measurableSet]
  have hC : MeasurableSet (C.point '' closedBall 0 (6 * θ)) :=
    ((isCompact_closedBall _ _).image C.smooth_point.continuous).measurableSet
  rw [surfaceMeasure, Measure.restrict_apply hC]
  exact measure_mono (subset_inter hB inter_subset_right)

/-- A physical fivefold area bound of the form used in the center selection gives the
positive mass condition on the fixed sixfold compact coordinate window. -/
theorem SphericalPoissonChartData.measure_closedBall_six_ge_of_physical
    {θ : ℝ} (hθ : 0 < θ) (D : SphericalPoissonChartData n (jointOuterBall n θ))
    {p : E (n + 2)} (hp : ‖p‖ = 1)
    {A : E (n + 1) →ₗᵢ[ℝ] E (n + 2)} (hA : ∀ x, ⟪p, A x⟫_ℝ = 0)
    (honto : ∀ z : (ℝ ∙ (-p))ᗮ, ∃ x, A x = z.val)
    (hPoint : D.chart.point = fun x => sphericalCoordinateChart p A (D.radius • x))
    (hsmall : (5 * θ * D.radius) ^ 2 ≤ 1) {m : ℝ≥0∞}
    (hm : m * ENNReal.ofReal (D.normalization * D.radius ^ (n - 1)) ≤
      ENNReal.ofReal D.areaFactor * surfaceMeasure D.interface (closedBall p (5 * θ * D.radius))) :
    m ≤ D.measure (closedBall 0 (6 * θ)) := by
  let a := ENNReal.ofReal (D.areaFactor / (D.normalization * D.radius ^ (n - 1)))
  let C := SphereChartWindow.stereographic hp hA honto D.radius_pos.ne'
  have hLK : closedBall (0 : E (n + 1)) (6 * θ) ⊆ jointOuterBall n θ :=
    closedBall_subset_closedBall (by linarith)
  have he : rescaledSphereArea (surfaceMeasure D.interface) C.point C.coord
      (jointOuterBall n θ) a (closedBall 0 (6 * θ)) = D.measure (closedBall 0 (6 * θ)) := by
    unfold SphericalPoissonChartData.measure
    rw [rescaledSphereArea_apply_of_subset C.measurable_coord isClosed_closedBall.measurableSet hLK C.coord_point,
      rescaledSphereArea_apply_of_subset D.chart.measurable_coord isClosed_closedBall.measurableSet hLK D.chart.coord_point,
      hPoint]
    rfl
  have h₁ := rescaledSphereArea_chord_five_le_closedBall_six D.hypersurface hp hA honto
    D.radius_pos hθ hsmall a
  have h₂ : m ≤ a * surfaceMeasure D.interface (closedBall p (5 * θ * D.radius)) := by
    have hDen : 0 < D.normalization * D.radius ^ (n - 1) :=
      mul_pos D.normalization_pos (pow_pos D.radius_pos _)
    have he' : a * surfaceMeasure D.interface (closedBall p (5 * θ * D.radius)) =
        (ENNReal.ofReal D.areaFactor * surfaceMeasure D.interface (closedBall p (5 * θ * D.radius))) /
          ENNReal.ofReal (D.normalization * D.radius ^ (n - 1)) := by
      unfold a
      rw [ENNReal.ofReal_div_of_pos hDen]
      simp only [ENNReal.div_eq_inv_mul]
      ac_rfl
    rw [he']
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hDen).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2 hm
  exact h₂.trans (h₁.trans_eq he)

theorem SphericalPoissonChartData.chartImage_outer_subset_chord {θ : ℝ} (hθ : 0 ≤ θ)
    (D : SphericalPoissonChartData n (jointOuterBall n θ))
    {p : E (n + 2)} (hp : ‖p‖ = 1)
    {A : E (n + 1) →ₗᵢ[ℝ] E (n + 2)} (hA : ∀ x, ⟪p, A x⟫_ℝ = 0)
    (hPoint : D.chart.point = fun x => sphericalCoordinateChart p A (D.radius • x)) :
    D.chart.point '' jointOuterBall n θ ⊆ closedBall p (11 * θ * D.radius) := by
  rw [hPoint]
  exact sphericalCoordinateChart_image_closedBall_subset_chord hp hA D.radius_pos
    (mul_nonneg (by norm_num) hθ)

/-- A physical upper area bound on the outer chord ball also bounds the actual
renormalized mass on the fixed outer coordinate window. -/
theorem SphericalPoissonChartData.measure_outer_le_of_physical
    {θ : ℝ} (hθ : 0 ≤ θ) (D : SphericalPoissonChartData n (jointOuterBall n θ))
    {p : E (n + 2)} (hp : ‖p‖ = 1)
    {A : E (n + 1) →ₗᵢ[ℝ] E (n + 2)} (hA : ∀ x, ⟪p, A x⟫_ℝ = 0)
    (hPoint : D.chart.point = fun x => sphericalCoordinateChart p A (D.radius • x))
    {C : ℝ≥0∞}
    (hBound : ENNReal.ofReal D.areaFactor * surfaceMeasure D.interface (closedBall p (11 * θ * D.radius)) ≤
      C * ENNReal.ofReal (D.normalization * D.radius ^ (n - 1))) :
    D.measure (jointOuterBall n θ) ≤ C := by
  let den := D.normalization * D.radius ^ (n - 1)
  have hden : 0 < den := mul_pos D.normalization_pos (pow_pos D.radius_pos _)
  have hMeas : MeasurableSet (jointOuterBall n θ) := isClosed_closedBall.measurableSet
  unfold SphericalPoissonChartData.measure
  rw [rescaledSphereArea_mass D.chart.measurable_coord hMeas D.chart.coord_point]
  refine (mul_le_mul_right (measure_mono (D.chartImage_outer_subset_chord hθ hp hA hPoint)) _).trans ?_
  change ENNReal.ofReal (D.areaFactor / den) *
    surfaceMeasure D.interface (closedBall p (11 * θ * D.radius)) ≤ C
  rw [ENNReal.ofReal_div_of_pos hden]
  have he (a b c : ℝ≥0∞) : (a / b) * c = (a * c) / b := by
    simp only [ENNReal.div_eq_inv_mul, mul_assoc]
  rw [he]
  exact (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hden).ne')
    (Or.inl ENNReal.ofReal_ne_top)).2 hBound

end YauGap.Limit
