module

public import YauGap.Spectral.NormalChainMixedMeasure
public import YauGap.Spectral.NormalChainPhysicalBudget

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

variable {n : ℕ}
local notation "S" => BesselTraceSphere (E (n+2))

theorem normal_chain_sphere_density_pull (f : E (n+2)→ℝ) :
    normalChainDensity (normalChainSphereVolume n) (fun y:S=>f y.val)=
      normalChainSphericalMeasure (normalChainDensity (sphereVolume n) f) := by
  let e : S→E (n+2) := Subtype.val
  have he : MeasurableEmbedding e := MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet
  have hPres : MeasurePreserving e (normalChainSphereVolume n) (sphereVolume n) :=
    ⟨he.measurable,normal_chain_sphereVolume_map n⟩
  ext A hA
  rw [normalChainSphericalMeasure, Measure.comap_apply _ he.injective (fun s hs=>he.measurableSet_image' hs) _ hA,
    normalChainDensity,normalChainDensity,withDensity_apply _ hA,withDensity_apply _ (he.measurableSet_image' hA)]
  exact hPres.setLIntegral_comp_emb he (fun y=>ENNReal.ofReal (f y)) A

theorem normal_chain_sphere_density_test (μ : Measure (E (n+2))) [IsFiniteMeasure μ]
    (f φ : E (n+2)→ℝ) (hf : Integrable f μ) (h₀:0≤ᵐ[μ] f)
    (hSup : ∀ᵐ y ∂μ,y ∈ sphere 0 1) (hφ : Measurable φ) :
    (∫ y:S,φ y.val ∂normalChainSphericalMeasure (normalChainDensity μ f)) =
      ∫ y,φ y*f y ∂μ := by
  let ν := normalChainDensity μ f
  let : IsFiniteMeasure ν := normal_chain_density_finite _ _ hf h₀
  have hMap := normal_chain_spherical_measure_map ν (normal_chain_density_ae μ f hSup)
  calc
    _ = ∫ y,φ y ∂(normalChainSphericalMeasure ν).map Subtype.val :=
      (integral_map measurable_subtypeVal.aemeasurable hφ.aestronglyMeasurable).symm
    _ = _ := by
      rw [hMap,normal_chain_density_integral _ _ _ hf.aemeasurable h₀]
      exact integral_congr_ae (ae_of_all _ fun y=>mul_comm _ _)

variable {M : Set (E (n+2))} {c : Separation.Round n→Bool}
variable {hM : Hypersurface M} {hc : Separation.GlobalSides (Separation.wall M) c}
variable {r : ℝ} {g q u v : testSpace hM}

/-- The literal mixed bulk measure on the fixed sphere. -/
theorem normal_chain_physical_gradient_inner_integrable
    (P : NormalChainPhysicalPair hM hc r g q)
    (Q : NormalChainPhysicalPair hM hc r u v) :
    Integrable (fun y:E (n+2)=>⟪P.bulkGradient y,Q.bulkGradient y⟫_ℝ) (sphereVolume n) := by
  have h := P.bulk_gradient_memLp.norm.integrable_mul Q.bulk_gradient_memLp.norm
  exact h.mono' (P.bulkGradient_measurable.inner Q.bulkGradient_measurable)
    (ae_of_all _ fun y=>by change |⟪P.bulkGradient y,Q.bulkGradient y⟫_ℝ|≤‖P.bulkGradient y‖*‖Q.bulkGradient y‖;exact abs_real_inner_le_norm (P.bulkGradient y) (Q.bulkGradient y))

noncomputable def normalChainPhysicalMixedMeasure
    (P : NormalChainPhysicalPair hM hc r g q) (Q : NormalChainPhysicalPair hM hc r u v) :
    SignedMeasure S :=
  normalChainSignedDensity (normalChainSphereVolume n) (fun y:S=>⟪P.bulkGradient y.val,Q.bulkGradient y.val⟫_ℝ)
    (by
      have h := normal_chain_physical_gradient_inner_integrable P Q
      rw [← normal_chain_sphereVolume_map n] at h
      exact h.comp_aemeasurable measurable_subtypeVal.aemeasurable)

theorem normal_chain_physical_mixed_variation
    (P : NormalChainPhysicalPair hM hc r g q) (Q : NormalChainPhysicalPair hM hc r u v) :
    (normalChainPhysicalMixedMeasure P Q).variation≤
      normalChainSphericalMeasure P.bulkEnergy+normalChainSphericalMeasure Q.bulkEnergy := by
  unfold normalChainPhysicalMixedMeasure
  have hP := P.bulk_gradient_memLp
  have hQ := Q.bulk_gradient_memLp
  rw [← normal_chain_sphereVolume_map n] at hP hQ
  refine (normal_chain_signed_mixed_variation (normalChainSphereVolume n) _ _
    (hP.comp_of_map measurable_subtypeVal.aemeasurable) (hQ.comp_of_map measurable_subtypeVal.aemeasurable) _).trans ?_
  change normalChainDensity (normalChainSphereVolume n) (fun y:S=>‖P.bulkGradient y.val‖^2)+
    normalChainDensity (normalChainSphereVolume n) (fun y:S=>‖Q.bulkGradient y.val‖^2)≤_
  rw [normal_chain_sphere_density_pull (fun y=>‖P.bulkGradient y‖^2),normal_chain_sphere_density_pull (fun y=>‖Q.bulkGradient y‖^2)]
  exact le_rfl

theorem normal_chain_physical_mixed_test
    (P : NormalChainPhysicalPair hM hc r g q) (Q : NormalChainPhysicalPair hM hc r u v)
    (φ:E (n+2)→ℝ) (hφ:Measurable φ) (C:ℝ) (hC:∀y:S,|φ y.val|≤C) :
    (∫ᵛ y:S,φ y.val ∂•normalChainPhysicalMixedMeasure P Q)=
      ∫ y,φ y*⟪P.bulkGradient y,Q.bulkGradient y⟫_ℝ ∂sphereVolume n := by
  rw [normalChainPhysicalMixedMeasure,normal_chain_signed_density_integral _ _ _ (fun y:S=>φ y.val) (hφ.comp measurable_subtypeVal) C hC]
  exact normal_chain_sphereVolume_integral _ (hφ.aestronglyMeasurable.mul (P.bulkGradient_measurable.inner Q.bulkGradient_measurable))

end YauGap.Spectral
