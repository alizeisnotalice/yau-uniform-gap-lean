module

public import YauGap.Spectral.NormalChainPhysicalRadial
public import YauGap.Spectral.NormalChainAreaMeasure
public import YauGap.Spectral.NormalChainEnergy
public import YauGap.Hodge.ProductTest

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent YauGap.Hodge

namespace YauGap.Spectral

variable {n : ℕ} {M : Set (E (n+2))} {c : Separation.Round n → Bool}
variable {hM : Hypersurface M} {hc : Separation.GlobalSides (Separation.wall M) c}
variable {r : ℝ} {g q : testSpace hM}

namespace NormalChainPhysicalPair

theorem bulkEnergy_eq_neighbor (P : NormalChainPhysicalPair hM hc r g q)
    (hr : 0<r) (hP : IsNormalPair hM (embed hM g).val (r • (embed hM q).val)) :
    P.bulkEnergy.real univ = ⟪embed hM g,embed hM q⟫_ℝ := by
  rw [bulkEnergy,normal_chain_density_mass_real _ _ P.gradient_energy_integrable (ae_of_all _ fun _=>sq_nonneg _)]
  have h : (∫ y,‖P.bulkGradient y‖^2 ∂sphereVolume n) =
      ‖sideGradientL2 (unitSphere n) (normalChainBulkJet hM r q).val‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    calc
      _ = ∫ y,‖P.bulkGradient y‖^2 ∂sideMeasure (unitSphere n) :=
        congrArg (fun μ=>∫ y,‖P.bulkGradient y‖^2 ∂μ) (sideMeasure_unitSphere n).symm
      _ = _ := integral_congr_ae ((P.gradientRep.filter_mono (ae_mono (le_of_eq (sideMeasure_unitSphere n)))).mono fun y hy=>by
        change ‖P.bulkGradient y‖^2 = ⟪sideGradientL2 (unitSphere n) (normalChainBulkJet hM r q).val y,
          sideGradientL2 (unitSphere n) (normalChainBulkJet hM r q).val y⟫_ℝ
        rw [hy,real_inner_self_eq_norm_sq]; rfl)
  rw [h,normal_chain_bulk_gradient_energy hM hr g q hP]

theorem hessian_sqrt_memLp (P : NormalChainPhysicalPair hM hc r g q) :
    MemLp (fun y=>Real.sqrt (P.bulkHessian y)) 2 (sphereVolume n) := by
  refine (memLp_two_iff_integrable_sq_norm
    (Real.continuous_sqrt.comp_aestronglyMeasurable P.hessian_energy_integrable.aestronglyMeasurable)).mpr ?_
  exact P.hessian_energy_integrable.congr (P.hessian_energy_nonneg.mono fun y hy=>by
    change P.bulkHessian y=‖Real.sqrt (P.bulkHessian y)‖^2
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hy])

theorem bulk_gradient_memLp (P : NormalChainPhysicalPair hM hc r g q) :
    MemLp P.bulkGradient 2 (sphereVolume n) :=
  (memLp_two_iff_integrable_sq_norm P.bulkGradient_measurable).mpr P.gradient_energy_integrable

theorem divergenceVolume_budget (P : NormalChainPhysicalPair hM hc r g q)
    (hr : 0<r) (hP : IsNormalPair hM (embed hM g).val (r • (embed hM q).val)) :
    P.divergenceVolume.real univ ≤ Real.sqrt (2*B hM g q)*Real.sqrt (‖embed hM g‖*‖embed hM q‖) := by
  rw [divergenceVolume,normal_chain_density_mass_real _ _ P.divergence_volume_integrable (ae_of_all _ fun _=>by positivity)]
  have hCS := normal_chain_local_cauchy (sphereVolume n)
    (fun y=>Real.sqrt (P.bulkHessian y)) (fun y=>‖P.bulkGradient y‖)
    P.hessian_sqrt_memLp P.bulk_gradient_memLp.norm
  have hH : (∫ y,(Real.sqrt (P.bulkHessian y))^2 ∂sphereVolume n)=2*B hM g q :=
    (integral_congr_ae (P.hessian_energy_nonneg.mono fun y hy=>by
      change (Real.sqrt (P.bulkHessian y))^2=P.bulkHessian y
      rw [Real.sq_sqrt hy])).trans P.hessianEnergy
  have hG : (∫ y,‖P.bulkGradient y‖^2 ∂sphereVolume n) ≤ ‖embed hM g‖*‖embed hM q‖ := by
    rw [← normal_chain_density_mass_real _ _ P.gradient_energy_integrable (ae_of_all _ fun _=>sq_nonneg _)]
    change P.bulkEnergy.real univ ≤ _
    exact (P.bulkEnergy_eq_neighbor hr hP).trans_le (real_inner_le_norm _ _)
  rw [hH] at hCS
  exact (le_abs_self _).trans (hCS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (Real.sqrt_nonneg _)))

theorem area_value_energy (P : NormalChainPhysicalPair hM hc r g q) :
    (∫ y,P.a y^2 ∂surfaceMeasure M)=‖embed hM g‖^2 := by
  change surfaceMass M P.a=_
  rw [← surfaceL2_norm_sq hM P.ha.continuous,← P.aRep]
  rfl

theorem area_next_energy (P : NormalChainPhysicalPair hM hc r g q) :
    (∫ y,P.b y^2 ∂surfaceMeasure M)=‖embed hM q‖^2 := by
  change surfaceMass M P.b=_
  rw [← surfaceL2_norm_sq hM P.hb.continuous,← P.bRep]
  rfl

theorem area_gradient_energy (P : NormalChainPhysicalPair hM hc r g q) :
    (∫ y,‖surfaceGradient M P.a y‖^2 ∂surfaceMeasure M)=‖grad hM g‖^2 := by
  change dirichletEnergy M P.a=_
  rw [← surfaceGradientL2_norm_sq hM (P.ha.of_le (by simp))]
  have hR := repr_of_value hM g P.ha P.aRep
  change _=‖g.val.snd‖^2
  rw [hR,smoothPair_snd]

theorem divergenceBoundary_budget (P : NormalChainPhysicalPair hM hc r g q) :
    P.divergenceBoundary.real univ≤‖embed hM q‖*‖grad hM g‖ := by
  rw [divergenceBoundary,normal_chain_density_mass_real _ _ P.divergence_boundary_integrable (ae_of_all _ fun _=>by positivity)]
  have hb : MemLp (fun y=>|P.b y|) 2 (surfaceMeasure M) := (memLp_surface hM P.hb.continuous).norm
  have ha : MemLp (fun y=>‖surfaceGradient M P.a y‖) 2 (surfaceMeasure M) :=
    (memLp_surfaceGradient hM (P.ha.of_le (by simp))).norm
  have hCS := normal_chain_local_cauchy (surfaceMeasure M) (fun y=>|P.b y|)
    (fun y=>‖surfaceGradient M P.a y‖) hb ha
  simp_rw [sq_abs] at hCS
  rw [P.area_next_energy,P.area_gradient_energy,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)] at hCS
  exact (le_abs_self _).trans hCS

theorem area_energy_mass (P : NormalChainPhysicalPair hM hc r g q) :
    (normalChainAreaEnergy M P.a).real univ=‖embed hM g‖^2 := by
  change (normalChainDensity (surfaceMeasure M) (fun y=>P.a y^2)).real univ=_
  exact (normal_chain_density_mass_real _ (fun y=>P.a y^2)
    (integrable_surface_of_continuous hM (P.ha.continuous.pow 2))
    (ae_of_all _ fun _=>sq_nonneg _)).trans P.area_value_energy

/-- The exact squared Hessian pairing for the physical pair
is controlled by its own Reilly energy and the real product test
gradient-square energy. -/
theorem chainpair_error_budget (P : NormalChainPhysicalPair hM hc r g q)
    {u v : testSpace hM} (Q : NormalChainPhysicalPair hM hc r u v)
    (Y : E (n+2) → E (n+2)) (hY : ContDiff ℝ ∞ Y)
    (C : ℝ) (hC : 0≤C)
    (hYC : ∀ y,‖y‖=1→ covariantEnergy Y y≤C ∧ ‖radialTangentField Y y‖^2≤C) :
    |∫ y,glueSphereRegions M c (fun s z=>covariantTensorPair (gradient (P.f s))
        (fun p=>Q.f s p • Y p) z) y ∂sphereVolume n| ≤
      Real.sqrt (2*B hM g q)*Real.sqrt (2*C*((∫ y,(Q.v y)^2 ∂sphereVolume n)+Q.bulkEnergy.real univ)) := by
  let U s y := covariantCoordinates (covariantDerivative (gradient (P.f s)) y)
  let Z s y := Q.f s y • Y y
  let V s y := covariantCoordinates (covariantDerivative (Z s) y)
  have hSq (s : Bool) (y : E (n+2)) (hy : y∈closure (Separation.region M c s)) : ‖y‖=1 := by
    have h := closure_minimal ((Separation.region_subset M c s).trans sdiff_subset) isClosed_sphere hy
    simpa only [mem_sphere,dist_zero_right] using h
  have hUS : ∀ s, ContinuousOn (U s) (closure (Separation.region M c s)) := by
    intro s y hy
    have hy₁:=hSq s y hy
    have hy₀ : y≠0 := by intro h; simp [h] at hy₁
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_covariantCoordinates_local
    apply contDiffAt_radialTangentField hy₀
    rw [radialRetraction_eq_self_of_norm_eq_one (hSq s y hy)]
    exact contDiffAt_sphereGradient_of_contDiffAt (P.fSmooth s y hy)
  have hVS : ∀ s, ContinuousOn (V s) (closure (Separation.region M c s)) := by
    intro s y hy
    have hy₁:=hSq s y hy
    have hy₀ : y≠0 := by intro h; simp [h] at hy₁
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_covariantCoordinates_local
    apply contDiffAt_radialTangentField hy₀
    rw [radialRetraction_eq_self_of_norm_eq_one (hSq s y hy)]
    exact (Q.fSmooth s y hy).smul hY.contDiffAt
  have hu := memLp_glueSphereRegions hM hc hUS
  have hv := memLp_glueSphereRegions hM hc hVS
  rw [sphereVolume_eq_twoSided hM] at hu hv
  have hCS := abs_integral_inner_le_sq hu hv
  have hU : (∫ y,‖glueSphereRegions M c U y‖^2 ∂sphereVolume n) = 2*B hM g q := by
    refine (integral_congr_ae ?_).trans P.hessianEnergy
    filter_upwards [normal_chain_ae_chamber (c:=c) hM] with y hy
    have ho (s : Bool) (hs : y∈Separation.region M c s) : ‖glueSphereRegions M c U y‖^2 =
        glueSphereRegions M c (sphereHessianSquared ∘ P.f) y := by
      rw [eqOn_glueSphereRegions U s hs,eqOn_glueSphereRegions _ s hs,covariantCoordinates_norm_sq]
      exact covariantGradientEnergy_eq_sphereHessianSquared (hSq s y (subset_closure hs))
        ((P.fSmooth s y (subset_closure hs)).of_le (by simp)) (Eventually.of_forall (P.fEuler s))
    exact hy.elim (ho false) (ho true)
  have hV := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hVq : Integrable (fun y=>Q.v y^2) (sphereVolume n) := by
    rw [← sphereVolume_eq_twoSided hM]
    apply (integrableOn_glueSphereRegions hM hc (fun s y hy=>
      ((Q.fSmooth s y hy).continuousAt.pow 2).continuousWithinAt)).congr
    filter_upwards [ae_restrict_mem (μ:=(μHE[n+1]:Measure (E (n+2)))) (isClosed_sphere.measurableSet.diff hM.1.measurableSet)] with y hy
    by_cases hys:y∈Separation.region M c false <;>
      rw [show Q.v y=glueSphereRegions M c Q.f y from Q.vChambers (by simpa only [unitSphere_eq_sphere] using hy.1)] <;>
      simp [glueSphereRegions,hys]
  have hVb : (∫ y,‖glueSphereRegions M c V y‖^2 ∂sphereVolume n) ≤
      2*C*((∫ y,Q.v y^2 ∂sphereVolume n)+Q.bulkEnergy.real univ) := by
    rw [bulkEnergy,normal_chain_density_mass_real _ _ Q.gradient_energy_integrable (ae_of_all _ fun _=>sq_nonneg _),
      ← integral_add hVq Q.gradient_energy_integrable,← integral_const_mul]
    apply integral_mono_ae hV ((hVq.add Q.gradient_energy_integrable).const_mul _)
    filter_upwards [normal_chain_ae_chamber (c:=c) hM] with y hy
    have ho (s : Bool) (hs : y∈Separation.region M c s) :
        ‖glueSphereRegions M c V y‖^2 ≤ 2*C*(Q.v y^2+‖Q.bulkGradient y‖^2) := by
      have hy₁ := hSq s y (subset_closure hs)
      have hVeq : Q.v y=Q.f s y :=
        (Q.vChambers (show y∈unitSphere n from hy₁)).trans (eqOn_glueSphereRegions Q.f s hs)
      rw [eqOn_glueSphereRegions V s hs,covariantCoordinates_norm_sq,hVeq,bulkGradient,eqOn_glueSphereRegions _ s hs]
      have hBound := covariantEnergy_smul_le hy₁ ((Q.fSmooth s y (subset_closure hs)).differentiableAt (by simp))
        (Q.fEuler s y) (hY.contDiffAt.of_le (by simp))
      change covariantEnergy (Z s) y ≤ 2*C*(Q.f s y^2+‖gradient (Q.f s) y‖^2)
      exact hBound.trans (by
        have h₁ := mul_le_mul_of_nonneg_left (hYC y hy₁).1 (sq_nonneg (Q.f s y))
        have h₂ := mul_le_mul_of_nonneg_left (hYC y hy₁).2 (sq_nonneg ‖gradient (Q.f s) y‖)
        linarith only [h₁,h₂])
    exact hy.elim (ho false) (ho true)
  have hEq : (∫ y,glueSphereRegions M c (fun s z=>covariantTensorPair (gradient (P.f s)) (Z s) z) y ∂sphereVolume n) =
      ∫ y,⟪glueSphereRegions M c U y,glueSphereRegions M c V y⟫_ℝ ∂sphereVolume n := by
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by
      by_cases hy:y∈Separation.region M c false <;>
        simp [glueSphereRegions,hy,U,V,covariantTensorPair_eq_inner]
  rw [hU] at hCS
  rw [hEq]
  exact hCS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hVb) (Real.sqrt_nonneg _))

end NormalChainPhysicalPair

end YauGap.Spectral
