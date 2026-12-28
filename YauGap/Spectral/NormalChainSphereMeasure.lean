module

public import YauGap.Spectral.BesselTraceRadialBound
public import YauGap.Spectral.BesselTraceSphereJet

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal MeasureTheory Topology InnerProductSpace
open YauGap.Geometry YauGap.Harmonic YauGap.Limit

namespace YauGap.Spectral

variable {n : ℕ}

noncomputable def normalChainSphericalMeasure (μ : Measure (E (n+2))) :
    Measure (BesselTraceSphere (E (n+2))) := μ.comap Subtype.val

instance normal_chain_spherical_measure_finite (μ : Measure (E (n+2))) [IsFiniteMeasure μ] :
    IsFiniteMeasure (normalChainSphericalMeasure μ) :=
  inferInstanceAs (IsFiniteMeasure (μ.comap (Subtype.val : BesselTraceSphere (E (n+2)) → E (n+2))))

theorem normal_chain_spherical_measure_map (μ : Measure (E (n+2)))
    (hμ : ∀ᵐ y ∂μ, y ∈ sphere (0 : E (n+2)) 1) :
    (normalChainSphericalMeasure μ).map Subtype.val = μ := by
  rw [normalChainSphericalMeasure,map_comap_subtypeVal isClosed_sphere.measurableSet]
  exact Measure.restrict_eq_self_of_ae_mem hμ

theorem normal_chain_spherical_measure_mass (μ : Measure (E (n+2)))
    (hμ : ∀ᵐ y ∂μ, y ∈ sphere (0 : E (n+2)) 1) :
    normalChainSphericalMeasure μ univ = μ univ := by
  rw [← normal_chain_spherical_measure_map μ hμ,Measure.map_apply measurable_subtypeVal MeasurableSet.univ,
    preimage_univ,normal_chain_spherical_measure_map μ hμ]

theorem normal_chain_sphere_radial_integral (μ : Measure (E (n+2)))
    (hμ : ∀ᵐ y ∂μ, y ∈ sphere (0 : E (n+2)) 1)
    (x : BesselTraceSphere (E (n+2))) (F : ℝ → ℝ) (hF : Measurable F) :
    (∫ r,F r ∂besselTraceRadialPush (normalChainSphericalMeasure μ) x) =
      ∫ y,F (normalChainAngularRadius (x : E (n+2)) y) ∂μ := by
  have hAngle : Measurable (normalChainAngularRadius (x : E (n+2))) :=
    (Real.continuous_arccos.comp (continuous_const.inner continuous_id)).measurable
  rw [besselTraceRadialPush,integral_map (bessel_trace_angular_radius_continuous x).measurable.aemeasurable hF.aestronglyMeasurable]
  have hm : Measurable (fun y:E (n+2) => F (normalChainAngularRadius (x:E (n+2)) y)) := hF.comp hAngle
  calc
    _ = ∫ y, F (normalChainAngularRadius (x:E (n+2)) y) ∂(normalChainSphericalMeasure μ).map Subtype.val :=
      (integral_map measurable_subtypeVal.aemeasurable hm.aestronglyMeasurable).symm
    _ = _ := congrArg (fun ν => ∫ y,F (normalChainAngularRadius (x:E (n+2)) y) ∂ν)
      (normal_chain_spherical_measure_map μ hμ)

/-- Actual supported ambient density measures can be used in the radial
moving-measure inequality without changing their scalar test values. -/
theorem normal_chain_radial_bound_of_ambient
    (η ξ : Measure (E (n+2))) [IsFiniteMeasure η] [IsFiniteMeasure ξ]
    (hη : ∀ᵐ y ∂η, y ∈ sphere (0 : E (n+2)) 1)
    (hξ : ∀ᵐ y ∂ξ, y ∈ sphere (0 : E (n+2)) 1)
    (x : BesselTraceSphere (E (n+2)))
    (h : ∀ b : ℝ → ℝ, ContDiff ℝ ∞ b → tsupport b ⊆ Ioo 0 (Real.pi/2) →
      (∀ t,b t ∈ Icc 0 1) →
      let r y := normalChainAngularRadius (x : E (n+2)) y
      (n:ℝ) * (∫ y, Real.cos (r y)*normalChainRadialCutoff b (r y) ∂η) -
        (∫ y, Real.sin (r y)*b (r y) ∂η) ≤
        ∫ y, Real.sin (r y)*normalChainRadialCutoff b (r y) ∂ξ) :
    BesselTraceRadialBound (normalChainSphericalMeasure η) (normalChainSphericalMeasure ξ) n x := by
  intro b hb hs hB
  have hφ := (normal_chain_radial_cutoff_smooth hb hs).1.continuous
  have hA : Measurable (fun t:ℝ=>Real.cos t*normalChainRadialCutoff b t) := (Real.continuous_cos.mul hφ).measurable
  have hB' : Measurable (fun t:ℝ=>Real.sin t*b t) := (Real.continuous_sin.mul hb.continuous).measurable
  have hZ : Measurable (fun t:ℝ=>Real.sin t*normalChainRadialCutoff b t) := (Real.continuous_sin.mul hφ).measurable
  rw [normal_chain_sphere_radial_integral η hη x _ hA,
    normal_chain_sphere_radial_integral η hη x _ hB',
    normal_chain_sphere_radial_integral ξ hξ x _ hZ]
  exact h b hb hs hB

end YauGap.Spectral
