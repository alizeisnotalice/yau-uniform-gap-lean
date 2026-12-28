module

public import YauGap.Spectral.BesselTraceAngular
public import YauGap.Spectral.NormalChainRadialMeasure

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The scalar radial inequality of a positive stress tensor, after
bounding its radial component by the energy. Unlike a tensor-valued
Radon--Nikodym representation, these continuous tests are directly
stable under weak measure convergence. -/
def BesselTraceRadialBound (η ξ : Measure (BesselTraceSphere E))
    (n : ℕ) (x : BesselTraceSphere E) : Prop :=
  ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b → tsupport b ⊆ Ioo 0 (Real.pi / 2) →
      (∀ t, b t ∈ Icc 0 1) →
    (n : ℝ) * (∫ r, Real.cos r * normalChainRadialCutoff b r ∂besselTraceRadialPush η x) -
      (∫ r, Real.sin r * b r ∂besselTraceRadialPush η x) ≤
      ∫ r, Real.sin r * normalChainRadialCutoff b r ∂besselTraceRadialPush ξ x

/-- The scalar radial test bound implies the positive angular measure
inequality. The open-ball cumulative convention is used throughout. -/
theorem bessel_trace_radial_bound_order (η ξ : Measure (BesselTraceSphere E))
    [IsFiniteMeasure η] [IsFiniteMeasure ξ] (n : ℕ) (x : BesselTraceSphere E)
    (D : BesselTraceRadialBound η ξ n x) {a b : ℝ} (ha : 0 < a) (hb : b ≤ Real.pi / 2) :
    let ν := besselTraceRadialPush η x
    let ζ := besselTraceRadialPush ξ x
    (volume.restrict (Ico a b)).withDensity
        (fun t => ENNReal.ofReal ((n : ℝ) * Real.cos t * radialCumulative ν t)) ≤
      (ν.restrict (Ico a b)).withDensity (fun t => ENNReal.ofReal (Real.sin t)) +
        (volume.restrict (Ico a b)).withDensity
          (fun t => ENNReal.ofReal (Real.sin t * radialCumulative ζ t)) := by
  let ν := besselTraceRadialPush η x
  let ζ := besselTraceRadialPush ξ x
  have hν := bessel_trace_radial_push_nonnegative η x
  have hζ := bessel_trace_radial_push_nonnegative ξ x
  apply normal_chain_radial_measure_order_of_smooth_tests ν ζ n _ ha hb
  intro ψ hψ hψS hψB
  have hs : Function.support ψ ⊆ Ioo 0 (Real.pi / 2) := (subset_tsupport ψ).trans hψS
  have hPos (t : ℝ) : 0 ≤ ψ t := (hψB t).1
  have hB (t : ℝ) : |ψ t| ≤ 1 := by rw [abs_of_nonneg (hPos t)]; exact (hψB t).2
  have hTest := normal_chain_radial_distribution_test ν ν ζ le_rfl n ψ
    hψ.continuous.measurable ⟨1, zero_le_one, hB⟩ hPos hs hν hζ _ rfl
    (D ψ hψ hψS hψB)
  have hMass : (∫ t in Ioo 0 (Real.pi / 2), Real.sin t * ψ t ∂ν) =
      ∫ t, Real.sin t * ψ t ∂ν := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht
    rw [Function.notMem_support.mp (fun h => ht (hs h)), mul_zero]
  have hLeft : (∫ t in Ioo 0 (Real.pi / 2), ((n : ℝ) * Real.cos t * ν.real (Iio t)) * ψ t) =
      (n : ℝ) * (∫ t in Ioo 0 (Real.pi / 2), ψ t * (Real.cos t * ν.real (Iio t))) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  have hRight : (∫ t in Ioo 0 (Real.pi / 2), (Real.sin t * ζ.real (Iio t)) * ψ t) =
      ∫ t in Ioo 0 (Real.pi / 2), ψ t * (Real.sin t * ζ.real (Iio t)) :=
    integral_congr_ae (ae_of_all _ fun t => mul_comm _ _)
  rw [hLeft, hMass, hRight]
  exact hTest


/-- The original Stieltjes comparison and exact adjacent power gain
can be applied directly to the scalar distributional bound. -/
theorem bessel_trace_radial_power_budget (η ξ : Measure (BesselTraceSphere E))
    [IsFiniteMeasure η] [IsFiniteMeasure ξ] (n q : ℕ) (x : BesselTraceSphere E)
    (D : BesselTraceRadialBound η ξ n x)
    {R C : ℝ} (hR : 0 < R) (hRπ : R ≤ Real.pi / 2) (hC : 0 ≤ C)
    (hξ : ∀ s, 0 < s → s ≤ R → radialCumulative (besselTraceRadialPush ξ x) s ≤ C * s^((q:ℝ)+1/2)) :
    ∀ t, 0 < t → t ≤ R →
      radialCumulative (besselTraceRadialPush η x) t ≤
        max (radialCumulative (besselTraceRadialPush η x) R / (Real.sin R)^n) (C * (Real.pi / 2)^n) *
          (t^n * (1 + ∫ s in t..R, s^((q:ℝ)+1/2-(n:ℝ)))) := by
  apply spherical_radial_power_budget _ _ n q hR hRπ hC hξ
  intro t ht htR
  exact normal_chain_interval_flux_of_radial_measure_order _ _ n ht htR hRπ
    (bessel_trace_radial_bound_order η ξ n x D ht hRπ)

end YauGap.Spectral
