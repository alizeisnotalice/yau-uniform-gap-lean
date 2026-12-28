module

public import YauGap.Limit.RescaledChartLipschitz
public import YauGap.Limit.RescaledSampling

@[expose] public noncomputable section

open scoped BigOperators ContDiff ENNReal InnerProductSpace MeasureTheory NNReal Topology
open Filter Function InnerProductSpace MeasureTheory Metric Set

namespace YauGap.Limit

open Geometry Harmonic

/-- The actual chart pullbacks of the sphere's exceptional sets satisfy both the
moving-exception inclusion and the normalized summed budget used by the local
contradiction. The physical testing radius may vary at every selected center. -/
theorem exists_rotated_chart_sampling_exceptions {n : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (D : ℕ → SphericalPoissonChartData n (jointOuterBall n θ))
    {X : E (n + 1) → E (n + 2)} (hX : ContDiff ℝ 1 X)
    (hX₀ : ∀ v, ‖fderiv ℝ X 0 v‖ = ‖v‖)
    (B : ℕ → E (n + 2) →ₗᵢ[ℝ] E (n + 2))
    (hPoint : ∀ i, (D i).chart.point = fun x => B i (X ((D i).radius • x)))
    (hr : Tendsto (fun i => (D i).radius) atTop (𝓝 0))
    {U : Set (E (n + 1))} (hU : IsOpen U) (hUD : U ⊆ jointInnerBall n θ)
    (t ε : ℕ → ℝ) (ρ : ℕ → ℕ → E (n + 2) → ℝ)
    (Ebad : ℕ → ℕ → Set (E (n + 2))) (hMeas : ∀ i k, MeasurableSet (Ebad i k))
    (hRadius : ∀ k, ∀ᶠ i in atTop, ∀ x ∈ U, (2 * (D i).radius) * t k < ρ i k ((D i).chart.point x))
    (hPhysical : ∀ k, ∀ᶠ i in atTop, ∀ᵐ q ∂surfaceMeasure (D i).interface,
      q ∈ (D i).chart.point '' U →
      (∃ y ∈ (D i).chart.point '' jointInnerBall n θ,
        ∃ z ∈ (D i).chart.point '' jointInnerBall n θ,
          y ∈ ball q (ρ i k q) ∧ z ∈ ball q (ρ i k q) ∧
          ε k * t k < glueSphereRegions (D i).interface (D i).sides (D i).chambers y -
            glueSphereRegions (D i).interface (D i).sides (D i).chambers z) → q ∈ Ebad i k)
    (S : ℕ → Set (E (n + 2)))
    (hImage : ∀ i, (D i).chart.point '' jointOuterBall n θ ⊆ S i)
    (N : ℕ → ℕ) (C₀ : ℝ≥0∞)
    (hBudget : ∀ᶠ i in atTop,
      ENNReal.ofReal (D i).areaFactor *
        (∑ k ∈ Finset.range (N i), surfaceMeasure (D i).interface (Ebad i k ∩ S i)) ≤
          C₀ * ENNReal.ofReal ((D i).normalization * (D i).radius ^ (n - 1))) :
    ∃ A : ℕ → ℕ → Set (E (n + 1)),
      (∀ k, ∀ᶠ i in atTop,
        Exc U (jointInnerBall n θ) (D i).value (t k) (ε k * t k) ≤ᵐ[(D i).measure] A i k) ∧
      (∀ᶠ i in atTop, (∑ k ∈ Finset.range (N i), (D i).measure (A i k)) ≤ C₀) := by
  let K := jointOuterBall n θ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hConv : Convex ℝ K := convex_closedBall _ _
  have hSub : jointInnerBall n θ ⊆ K :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  let A (i k : ℕ) := (D i).chart.point ⁻¹' Ebad i k
  have hLip := SphericalPoissonChartData.lipschitzOn_chart_eventually D hX hX₀ B hPoint hK.isBounded hConv hr
  refine ⟨A, ?_, ?_⟩
  · intro k
    filter_upwards [hLip, hRadius k, hPhysical k] with i hi hρ hP
    let d := D i
    exact ae_exc_le_preimage_of_physical d.chart.smooth_point.continuous.measurable
      d.chart.measurable_coord d.chart.coord_point (hK.image d.chart.smooth_point.continuous).measurableSet
      hU (hUD.trans hSub) hSub hi hρ (hMeas i k) hP
  · filter_upwards [hBudget] with i hi
    let d := D i
    let den := d.normalization * d.radius ^ (n - 1)
    have hden : 0 < den := mul_pos d.normalization_pos (pow_pos d.radius_pos _)
    have h := sum_rescaledSphereArea_preimage_masses_le
      (η := surfaceMeasure d.interface) (a := ENNReal.ofReal (d.areaFactor / den))
      d.chart.smooth_point.continuous.measurable
      d.chart.measurable_coord d.chart.coord_point (hImage i) (Finset.range (N i)) (Ebad i)
      (fun j _ => hMeas i j) (le_refl _)
    change (∑ k ∈ Finset.range (N i), d.measure (A i k)) ≤ _ at h
    refine h.trans ?_
    change ENNReal.ofReal (d.areaFactor / den) *
      (∑ k ∈ Finset.range (N i), surfaceMeasure d.interface (Ebad i k ∩ S i)) ≤ C₀
    rw [ENNReal.ofReal_div_of_pos hden]
    have he (a b c : ℝ≥0∞) : (a / b) * c = (a * c) / b := by
      simp only [ENNReal.div_eq_inv_mul, mul_assoc]
    rw [he]
    exact (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hden).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2 hi

end YauGap.Limit
