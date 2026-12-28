module

public import YauGap.Spectral.NormalChainSubtypeDensity
public import YauGap.Spectral.NormalChainIntrinsicTests
public import YauGap.Spectral.NormalChainBulkTests
public import YauGap.Spectral.NormalChainChainPairLimit

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent YauGap.Hodge YauGap.Sampling

namespace YauGap.Spectral

variable {n : ℕ}
local notation "S" => BesselTraceSphere (E (n+2))

variable {M : Set (E (n+2))} {c : Separation.Round n→Bool}
variable {hM : Hypersurface M} {hc : Separation.GlobalSides (Separation.wall M) c}
variable {r : ℝ} {g q u : testSpace hM}

theorem normal_chain_shared_trace (P : NormalChainPhysicalPair hM hc r g q)
    (Q : NormalChainPhysicalPair hM hc r q u) : EqOn P.b Q.a M :=
  eqOn_of_surfaceL2_eq hM P.hb.continuous Q.ha.continuous (P.bRep.symm.trans Q.aRep)

theorem normal_chain_surface_support (hM : Hypersurface M) :
    ∀ᵐ y ∂surfaceMeasure M,y∈sphere (0:E (n+2)) 1 :=
  (ae_restrict_mem hM.1.measurableSet).mono fun y hy=>by
    simpa only [mem_sphere,dist_zero_right] using hM.2.2.1 y hy

noncomputable def normalChainPhysicalArea (P : NormalChainPhysicalPair hM hc r g q) :=
  normalChainSphericalMeasure (normalChainAreaEnergy M P.a)

noncomputable def normalChainPhysicalAreaGradient (P : NormalChainPhysicalPair hM hc r g q) :=
  normalChainSphericalMeasure (normalChainDensity (surfaceMeasure M) (fun y=>‖surfaceGradient M P.a y‖^2))

theorem normal_chain_physical_area_finite (P : NormalChainPhysicalPair hM hc r g q) :
    IsFiniteMeasure (normalChainPhysicalArea P) := by
  let : IsFiniteMeasure (normalChainAreaEnergy M P.a) := normal_chain_area_energy_finite hM P.a P.ha
  exact inferInstanceAs (IsFiniteMeasure (normalChainSphericalMeasure (normalChainAreaEnergy M P.a)))

theorem normal_chain_physical_area_gradient_finite (P : NormalChainPhysicalPair hM hc r g q) :
    IsFiniteMeasure (normalChainPhysicalAreaGradient P) := by
  let : IsFiniteMeasure (normalChainDensity (surfaceMeasure M) (fun y=>‖surfaceGradient M P.a y‖^2)) :=
    normal_chain_density_finite _ _ (integrable_surfaceGradient_sq hM (P.ha.of_le (by simp))) (ae_of_all _ fun _=>sq_nonneg _)
  exact inferInstanceAs (IsFiniteMeasure (normalChainSphericalMeasure (normalChainDensity (surfaceMeasure M) (fun y=>‖surfaceGradient M P.a y‖^2))))

theorem normal_chain_physical_area_test (P : NormalChainPhysicalPair hM hc r g q)
    (φ:E (n+2)→ℝ) (hφ:Measurable φ) :
    (∫ y:S,φ y.val ∂(normalChainPhysicalArea P))=∫ y,φ y*(P.a y)^2 ∂surfaceMeasure M := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  exact normal_chain_sphere_density_test _ _ _ (integrable_surface_of_continuous hM (P.ha.continuous.pow 2))
    (ae_of_all _ fun _=>sq_nonneg _) (normal_chain_surface_support hM) hφ

theorem normal_chain_physical_area_gradient_test (P : NormalChainPhysicalPair hM hc r g q)
    (φ:E (n+2)→ℝ) (hφ:Measurable φ) :
    (∫ y:S,φ y.val ∂(normalChainPhysicalAreaGradient P))=∫ y,φ y*‖surfaceGradient M P.a y‖^2 ∂surfaceMeasure M := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  exact normal_chain_sphere_density_test _ _ _ (integrable_surfaceGradient_sq hM (P.ha.of_le (by simp)))
    (ae_of_all _ fun _=>sq_nonneg _) (normal_chain_surface_support hM) hφ

theorem normal_chain_physical_energy_test (P : NormalChainPhysicalPair hM hc r g q)
    (φ:E (n+2)→ℝ) (hφ:Measurable φ) :
    (∫ y:S,φ y.val ∂normalChainSphericalMeasure P.bulkEnergy)=∫ y,φ y*‖P.bulkGradient y‖^2 ∂sphereVolume n := by
  let : IsFiniteMeasure (sphereVolume n) := finite_sphereVolume n
  exact normal_chain_sphere_density_test _ _ _ P.gradient_energy_integrable
    (ae_of_all _ fun _=>sq_nonneg _) (by rw [bessel_trace_sphere_volume_eq];exact ae_restrict_mem isClosed_sphere.measurableSet) hφ

theorem normal_chain_round_gradient_smooth (φ : E (n+2)→ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (roundGradient φ) := by
  rw [contDiff_iff_contDiffAt]
  exact fun y=>contDiffAt_sphereProjectedGradient_of_contDiffAt hφ.contDiffAt

theorem normal_chain_bulk_round_test (P : NormalChainPhysicalPair hM hc r g q)
    (φ : E (n+2)→ℝ) :
    (fun y=>⟪P.bulkGradient y,gradient φ y⟫_ℝ)=ᵐ[sphereVolume n]
      (fun y=>⟪P.bulkGradient y,roundGradient φ y⟫_ℝ) := by
  have hAE : ∀ᵐ y ∂sphereVolume n,y∈sphere (0:E (n+2)) 1 \ M := by
    rw [← sphereVolume_eq_twoSided hM]
    exact ae_restrict_mem (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
  filter_upwards [hAE] with y hy
  rw [← Separation.region_union M c] at hy
  have hEq (s:Bool) (hs:y∈Separation.region M c s) :
      ⟪P.bulkGradient y,gradient φ y⟫_ℝ=⟪P.bulkGradient y,roundGradient φ y⟫_ℝ := by
    unfold NormalChainPhysicalPair.bulkGradient
    rw [eqOn_glueSphereRegions (gradient ∘ P.f) s hs]
    simp only [Function.comp_apply]
    have hT : ⟪gradient (P.f s) y,y⟫_ℝ=0 := by rw [inner_gradient_left,P.fEuler]
    rw [roundGradient,roundProjection,inner_sub_right,real_inner_smul_right,hT,mul_zero,sub_zero]
  exact hy.elim (hEq false) (hEq true)

theorem normal_chain_surface_round_test (hM : Hypersurface M) (a φ : E (n+2)→ℝ) :
    EqOn (fun y=>⟪surfaceGradient M a y,surfaceGradient M φ y⟫_ℝ)
      (fun y=>⟪surfaceGradient M a y,roundGradient φ y⟫_ℝ) M := by
  intro y hy
  change ⟪surfaceTangent M y (gradient a y),surfaceTangent M y (gradient φ y)⟫_ℝ=_
  rw [real_inner_comm,local_surfaceTangent_pair hM hy,real_inner_comm]
  change ⟪surfaceTangent M y (gradient a y),gradient φ y⟫_ℝ=⟪surfaceTangent M y (gradient a y),roundGradient φ y⟫_ℝ
  have hT := local_surfaceTangent_pair hM hy y (gradient a y)
  rw [surfaceTangent_position_zero hM hy,inner_zero_left] at hT
  have hT' : ⟪surfaceTangent M y (gradient a y),y⟫_ℝ=0 := by rw [← real_inner_comm];exact hT.symm
  rw [roundGradient,roundProjection,inner_sub_right,real_inner_smul_right,hT',mul_zero,sub_zero]

end YauGap.Spectral
