module

public import YauGap.Spectral.NormalChainRadialLimit
public import YauGap.Spectral.NormalChainWeakEnergy

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

variable {n : ℕ}

/-- Lower semicontinuity of the actual weak gradient on the fixed sphere
when its physical energy measures converge on the spherical subtype. -/
theorem normal_chain_physical_weak_energy
    (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (c : ∀ i,Separation.Round n→Bool) (hc : ∀ i,Separation.GlobalSides (Separation.wall (M i)) (c i))
    (r : ℕ→ℝ) (g q : ∀ i,testSpace (hM i))
    (P : ∀ i,NormalChainPhysicalPair (hM i) (hc i) (r i) (g i) (q i))
    (G : Lp (E (n+2)) 2 (sideMeasure (unitSphere n)))
    (hG : ∀ z : Lp (E (n+2)) 2 (sideMeasure (unitSphere n)),
      Tendsto (fun i=>⟪sideGradientL2 (unitSphere n) (normalChainBulkJet (hM i) (r i) (q i)).val,z⟫_ℝ) atTop (𝓝 ⟪G,z⟫_ℝ))
    (η : Measure (BesselTraceSphere (E (n+2)))) [IsFiniteMeasure η]
    (hη : NormalChainWeakMeasure (fun i=>normalChainSphericalMeasure (P i).bulkEnergy) η) :
    (sphereVolume n).withDensity (fun y=>ENNReal.ofReal (‖G y‖^2)) ≤ η.map Subtype.val := by
  have hμ : (sideMeasure (unitSphere n)).withDensity (fun y=>ENNReal.ofReal (‖G y‖^2)) =
      (sphereVolume n).withDensity (fun y=>ENNReal.ofReal (‖G y‖^2)) :=
    congrArg (fun μ=>μ.withDensity (fun y=>ENNReal.ofReal (‖G y‖^2))) (sideMeasure_unitSphere n)
  rw [← hμ]
  apply normal_chain_weak_energy_measure_le _ _ _ _ hG
  intro φ hφ
  have hC (y : BesselTraceSphere (E (n+2))) : |φ y|≤1 := abs_le.mpr ⟨by linarith [(hφ y).1],(hφ y).2⟩
  have H := hη (fun y=>φ y.val) (φ.continuous.comp continuous_subtypeVal) ⟨1,hC⟩
  have hI (i : ℕ) : (∫ y,φ y*‖sideGradientL2 (unitSphere n)
      (normalChainBulkJet (hM i) (r i) (q i)).val y‖^2 ∂sideMeasure (unitSphere n)) =
      ∫ y : BesselTraceSphere (E (n+2)),φ y.val ∂normalChainSphericalMeasure (P i).bulkEnergy := by
    have he := integral_map (μ := normalChainSphericalMeasure (P i).bulkEnergy) measurable_subtypeVal.aemeasurable
      φ.continuous.aestronglyMeasurable
    rw [normal_chain_spherical_measure_map _ (P i).bulkEnergy_support] at he
    rw [← he,NormalChainPhysicalPair.bulkEnergy,normal_chain_density_integral _ _ _
      (P i).gradient_energy_integrable.aemeasurable (ae_of_all _ fun _=>sq_nonneg _)]
    calc
      _ = ∫ y,φ y*‖sideGradientL2 (unitSphere n) (normalChainBulkJet (hM i) (r i) (q i)).val y‖^2 ∂sphereVolume n :=
        congrArg (fun μ=>∫ y,φ y*‖sideGradientL2 (unitSphere n) (normalChainBulkJet (hM i) (r i) (q i)).val y‖^2 ∂μ)
          (sideMeasure_unitSphere n)
      _ = _ := integral_congr_ae ((P i).gradientRep.mono fun y hy=>by
        change φ y*‖sideGradientL2 (unitSphere n) (normalChainBulkJet (hM i) (r i) (q i)).val y‖^2=
          ‖(P i).bulkGradient y‖^2*φ y
        rw [hy,mul_comm]
        rfl)
  have he := integral_map (μ := η) measurable_subtypeVal.aemeasurable φ.continuous.aestronglyMeasurable
  simpa only [hI,he] using H

end YauGap.Spectral
