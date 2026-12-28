module

public import YauGap.Spectral.NormalChainHessianAction
public import YauGap.Spectral.NormalChainDensity

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent YauGap.Hodge

namespace YauGap.Spectral

variable {n : ℕ} {M : Set (E (n+2))} {c : Separation.Round n → Bool}
variable {hM : Hypersurface M} {hc : Separation.GlobalSides (Separation.wall M) c}
variable {r : ℝ} {g q : testSpace hM}

namespace NormalChainPhysicalPair

noncomputable def bulkGradient (P : NormalChainPhysicalPair hM hc r g q) :=
  glueSphereRegions M c (gradient ∘ P.f)

noncomputable def bulkHessian (P : NormalChainPhysicalPair hM hc r g q) :=
  glueSphereRegions M c (sphereHessianSquared ∘ P.f)

noncomputable def bulkEnergy (P : NormalChainPhysicalPair hM hc r g q) : Measure (E (n+2)) :=
  normalChainDensity (sphereVolume n) (fun y=>‖P.bulkGradient y‖^2)

noncomputable def divergenceVolume (P : NormalChainPhysicalPair hM hc r g q) : Measure (E (n+2)) :=
  normalChainDensity (sphereVolume n) (fun y=>Real.sqrt (P.bulkHessian y)*‖P.bulkGradient y‖)

noncomputable def divergenceBoundary (P : NormalChainPhysicalPair hM hc r g q) : Measure (E (n+2)) :=
  normalChainDensity (surfaceMeasure M) (fun y=>|P.b y| * ‖surfaceGradient M P.a y‖)

noncomputable def divergenceMass (P : NormalChainPhysicalPair hM hc r g q) : Measure (E (n+2)) :=
  P.divergenceVolume + P.divergenceBoundary

theorem bulkGradient_measurable (P : NormalChainPhysicalPair hM hc r g q) :
    AEStronglyMeasurable P.bulkGradient (sphereVolume n) := by
  have h := (Lp.aestronglyMeasurable (sideGradientL2 (unitSphere n) (normalChainBulkJet hM r q).val)).mono_measure
    (le_of_eq (sideMeasure_unitSphere n).symm)
  exact h.congr P.gradientRep

theorem gradient_energy_integrable (P : NormalChainPhysicalPair hM hc r g q) :
    Integrable (fun y=>‖P.bulkGradient y‖^2) (sphereVolume n) := by
  rw [← sideMeasure_unitSphere]
  apply ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
    (Lp.memLp (sideGradientL2 (unitSphere n) (normalChainBulkJet hM r q).val))).congr
  exact (P.gradientRep.filter_mono (ae_mono (le_of_eq (sideMeasure_unitSphere n)))).mono fun y h =>
    congrArg (fun z : E (n+2)=>‖z‖^2) h

theorem hessian_energy_nonneg (P : NormalChainPhysicalPair hM hc r g q) :
    0 ≤ᵐ[sphereVolume n] P.bulkHessian := by
  filter_upwards [normal_chain_ae_chamber (c := c) hM] with y hy
  have ho (s : Bool) (hs : y∈Separation.region M c s) : 0≤P.bulkHessian y := by
    have hy₁ : ‖y‖=1 := by simpa only [mem_sphere,dist_zero_right] using (Separation.region_subset M c s hs).1
    rw [bulkHessian,eqOn_glueSphereRegions _ s hs]
    exact sphereHessianSquared_nonneg hy₁ ((P.fSmooth s y (subset_closure hs)).of_le (by simp))
      (Eventually.of_forall (P.fEuler s))
  exact hy.elim (ho false) (ho true)

theorem hessian_energy_integrable (P : NormalChainPhysicalPair hM hc r g q) :
    Integrable P.bulkHessian (sphereVolume n) := by
  have hSmooth (s : Bool) (y : E (n+2)) (hy : y∈closure (Separation.region M c s)) :
      ContDiffAt ℝ ∞ (radialTangentField (gradient (P.f s))) y := by
    have h := closure_minimal ((Separation.region_subset M c s).trans sdiff_subset) isClosed_sphere hy
    have hy₁ : ‖y‖=1 := by simpa only [mem_sphere,dist_zero_right] using h
    have hy₀ : y≠0 := by intro h; simp [h] at hy₁
    apply contDiffAt_radialTangentField hy₀
    rw [radialRetraction_eq_self_of_norm_eq_one hy₁]
    exact contDiffAt_sphereGradient_of_contDiffAt (P.fSmooth s y hy)
  have hI : Integrable (glueSphereRegions M c (fun s y=>‖covariantCoordinates
      (covariantDerivative (gradient (P.f s)) y)‖^2)) (sphereVolume n) :=
    normal_chain_integrable_glued hM hc fun s y hy =>
      ((continuousAt_covariantCoordinates_local (hSmooth s y hy)).norm.pow 2).continuousWithinAt
  apply hI.congr
  filter_upwards [normal_chain_ae_chamber (c := c) hM] with y hy
  have ho (s : Bool) (hys : y∈Separation.region M c s) :
      glueSphereRegions M c (fun s y=>‖covariantCoordinates
        (covariantDerivative (gradient (P.f s)) y)‖^2) y = P.bulkHessian y := by
    rw [bulkHessian,eqOn_glueSphereRegions _ s hys,eqOn_glueSphereRegions _ s hys,
      covariantCoordinates_norm_sq]
    have hy₁ : ‖y‖=1 := by simpa only [mem_sphere,dist_zero_right] using (Separation.region_subset M c s hys).1
    exact covariantGradientEnergy_eq_sphereHessianSquared hy₁
      ((P.fSmooth s y (subset_closure hys)).of_le (by simp)) (Eventually.of_forall (P.fEuler s))
  exact hy.elim (ho false) (ho true)

theorem divergence_volume_integrable (P : NormalChainPhysicalPair hM hc r g q) :
    Integrable (fun y=>Real.sqrt (P.bulkHessian y)*‖P.bulkGradient y‖) (sphereVolume n) := by
  have h₁ : MemLp (fun y=>Real.sqrt (P.bulkHessian y)) 2 (sphereVolume n) := by
    refine (memLp_two_iff_integrable_sq_norm
      (Real.continuous_sqrt.comp_aestronglyMeasurable P.hessian_energy_integrable.aestronglyMeasurable)).mpr ?_
    exact P.hessian_energy_integrable.congr (P.hessian_energy_nonneg.mono fun y hy=>by
      change P.bulkHessian y = ‖Real.sqrt (P.bulkHessian y)‖^2
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hy])
  have h₂ : MemLp (fun y=>‖P.bulkGradient y‖) 2 (sphereVolume n) :=
    ((memLp_two_iff_integrable_sq_norm P.bulkGradient_measurable).mpr P.gradient_energy_integrable).norm
  exact h₁.integrable_mul h₂

theorem divergence_boundary_integrable (P : NormalChainPhysicalPair hM hc r g q) :
    Integrable (fun y=>|P.b y| * ‖surfaceGradient M P.a y‖) (surfaceMeasure M) :=
  surface_integrable_of_continuousOn hM (P.hb.continuous.abs.continuousOn.mul
    (continuousOn_surfaceGradient hM.2.2.2.1 (P.ha.of_le (by simp))).norm)

theorem bulkEnergy_finite (P : NormalChainPhysicalPair hM hc r g q) : IsFiniteMeasure P.bulkEnergy :=
  normal_chain_density_finite _ _ P.gradient_energy_integrable (ae_of_all _ fun _=>sq_nonneg _)

theorem divergenceMass_finite (P : NormalChainPhysicalPair hM hc r g q) : IsFiniteMeasure P.divergenceMass := by
  let : IsFiniteMeasure P.divergenceVolume :=
    normal_chain_density_finite _ _ P.divergence_volume_integrable (ae_of_all _ fun _=>by positivity)
  let : IsFiniteMeasure P.divergenceBoundary :=
    normal_chain_density_finite _ _ P.divergence_boundary_integrable (ae_of_all _ fun _=>by positivity)
  exact inferInstanceAs (IsFiniteMeasure (P.divergenceVolume+P.divergenceBoundary))

theorem bulkEnergy_support (P : NormalChainPhysicalPair hM hc r g q) :
    ∀ᵐ y ∂P.bulkEnergy,y∈sphere (0 : E (n+2)) 1 :=
  normal_chain_density_ae _ _ (by rw [bessel_trace_sphere_volume_eq]; exact ae_restrict_mem isClosed_sphere.measurableSet)

theorem divergenceMass_support (P : NormalChainPhysicalPair hM hc r g q) :
    ∀ᵐ y ∂P.divergenceMass,y∈sphere (0 : E (n+2)) 1 := by
  rw [divergenceMass,ae_add_measure_iff]
  exact ⟨normal_chain_density_ae _ _ (by rw [bessel_trace_sphere_volume_eq];exact ae_restrict_mem isClosed_sphere.measurableSet),
    normal_chain_density_ae _ _ ((ae_restrict_mem hM.1.measurableSet).mono fun y hy=>by
      simpa only [mem_sphere,dist_zero_right] using hM.2.2.1 y hy)⟩

/-- The actual normalized pair's positive energy measure has precisely
the moving radial estimate, with its volume Hessian-gradient and
boundary normal-tangent charge densities as the divergence majorant. -/
theorem radial_bound (P : NormalChainPhysicalPair hM hc r g q) (hr : 0<r)
    (x : BesselTraceSphere (E (n+2))) :
    BesselTraceRadialBound (normalChainSphericalMeasure P.bulkEnergy)
      (normalChainSphericalMeasure P.divergenceMass) n x := by
  let : IsFiniteMeasure P.bulkEnergy := P.bulkEnergy_finite
  let : IsFiniteMeasure P.divergenceMass := P.divergenceMass_finite
  apply normal_chain_radial_bound_of_ambient _ _ P.bulkEnergy_support P.divergenceMass_support x
  intro b hb hs hB
  let ρ y := normalChainAngularRadius (x:E (n+2)) y
  let Y := besselTraceSphereCutoff (x:E (n+2)) b
  let A y := Real.cos (ρ y)*normalChainRadialCutoff b (ρ y)
  let B y := Real.sin (ρ y)*b (ρ y)
  let Z y := Real.sin (ρ y)*normalChainRadialCutoff b (ρ y)
  have hx : ‖(x:E (n+2))‖=1 := by simpa only [mem_sphere,dist_zero_right] using x.property
  have hY : ContDiff ℝ ∞ Y := bessel_trace_sphere_cutoff_smooth _ hb hs
  have hZ₀ (y : E (n+2)) : 0≤Z y := by
    exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _))
      (integral_nonneg (indicator_nonneg fun t _ => (hB t).1))
  have hNorm (y : E (n+2)) (hy : ‖y‖=1) : ‖Y y‖=Z y := by
    change ‖normalChainRadialCutoff b (ρ y) • normalChainRadialVector (x:E (n+2)) y‖=_
    have hCut₀ : 0 ≤ normalChainRadialCutoff b (ρ y) := integral_nonneg (indicator_nonneg fun t _=>(hB t).1)
    rw [norm_smul,Real.norm_of_nonneg hCut₀,normal_chain_radial_vector_norm _ _ hx hy]
    exact mul_comm _ _
  let H s y := roundHessian (P.f s) y (sphereProjectedGradient (P.f s) y) (Y y)
  have hSigned := normal_chain_bulk_radial_signed hM hc P.fSmooth
    (fun s _ _=>Eventually.of_forall (P.fEuler s)) P.fHarmonic
    ((contDiff_const.mul P.ha : ContDiff ℝ ∞ (fun y=>(Real.sqrt r)⁻¹*P.a y)).differentiable (by simp))
    P.fTrace P.fCharge (x:E (n+2)) hx hb hs (fun t=>(hB t).1)
  have hEqG : glueSphereRegions M c (sphereProjectedGradient ∘ P.f) = P.bulkGradient := by
    funext y
    by_cases hy : y∈Separation.region M c false <;>
      simp [bulkGradient, glueSphereRegions,hy,sphereProjectedGradient_eq_gradient_of_radialDerivative_eq_zero (P.fEuler _ y)]
  rw [hEqG] at hSigned
  change (∫ y,‖P.bulkGradient y‖^2*((n:ℝ)*A y-B y) ∂sphereVolume n) ≤
    -(∫ y,(Real.sqrt r*P.b y)*⟪surfaceGradient M (fun z=>(Real.sqrt r)⁻¹*P.a z) y,Y y⟫_ℝ ∂surfaceMeasure M) -
      ∫ y,glueSphereRegions M c H y ∂sphereVolume n at hSigned
  have hBoundary : (∫ y, (Real.sqrt r*P.b y)*⟪surfaceGradient M (fun z=>(Real.sqrt r)⁻¹*P.a z) y,Y y⟫_ℝ
      ∂surfaceMeasure M) = ∫ y,P.b y*⟪surfaceGradient M P.a y,Y y⟫_ℝ ∂surfaceMeasure M := by
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by
      change (Real.sqrt r*P.b y)*⟪surfaceGradient M (fun z=>(Real.sqrt r)⁻¹*P.a z) y,Y y⟫_ℝ=_
      rw [normal_chain_surface_gradient_scale hM P.a P.ha,real_inner_smul_left]
      field_simp [(Real.sqrt_pos.mpr hr).ne']
  rw [hBoundary] at hSigned
  have hCut := (normal_chain_radial_cutoff_smooth hb hs).1.continuous
  have hρ : Continuous ρ := Real.continuous_arccos.comp (continuous_const.inner continuous_id)
  have hA : Continuous A := (Real.continuous_cos.comp hρ).mul (hCut.comp hρ)
  have hB' : Continuous B := (Real.continuous_sin.comp hρ).mul (hb.continuous.comp hρ)
  have hZ : Continuous Z := (Real.continuous_sin.comp hρ).mul (hCut.comp hρ)
  obtain ⟨C,hC⟩ := (isCompact_sphere (0:E (n+2)) 1 |>.image
    (continuous_abs.comp hZ)).bddAbove
  have hZB : ∀ᵐ y ∂sphereVolume n, ‖Z y‖≤C := by
    rw [bessel_trace_sphere_volume_eq]
    exact (ae_restrict_mem isClosed_sphere.measurableSet).mono fun y hy=>by
      simpa only [Function.comp_apply,Real.norm_eq_abs] using hC ⟨y,hy,rfl⟩
  have hV : Integrable (fun y=>(Real.sqrt (P.bulkHessian y)*‖P.bulkGradient y‖)*Z y) (sphereVolume n) :=
    P.divergence_volume_integrable.mul_bdd hZ.aestronglyMeasurable hZB
  have hD : Integrable (fun y=>(|P.b y| *‖surfaceGradient M P.a y‖)*Z y) (surfaceMeasure M) :=
    surface_integrable_of_continuousOn hM ((P.hb.continuous.abs.continuousOn.mul
      (continuousOn_surfaceGradient hM.2.2.2.1 (P.ha.of_le (by simp))).norm).mul hZ.continuousOn)
  have hHI : Integrable (glueSphereRegions M c H) (sphereVolume n) := by
    apply normal_chain_integrable_glued hM hc
    intro s y hy
    have h := P.fSmooth s y hy
    have hg := contDiffAt_sphereProjectedGradient_of_contDiffAt h
    unfold H roundHessian
    exact (((((h.fderiv_right (m:=∞) (by simp)).fderiv_right (m:=∞) (by simp)).continuousAt.clm_apply hg.continuousAt).clm_apply
      hY.continuous.continuousAt).sub (((h.continuousAt_fderiv (by simp)).clm_apply continuousAt_id).mul
        (hg.continuousAt.inner hY.continuous.continuousAt))).continuousWithinAt
  have hAbsH : (-(∫ y,glueSphereRegions M c H y ∂sphereVolume n)) ≤
      ∫ y,(Real.sqrt (P.bulkHessian y)*‖P.bulkGradient y‖)*Z y ∂sphereVolume n := by
    rw [← integral_neg]
    refine integral_mono_ae hHI.neg hV ?_
    filter_upwards [normal_chain_ae_chamber (c:=c) hM] with y hy
    have ho (s : Bool) (hys : y∈Separation.region M c s) :
        -glueSphereRegions M c H y ≤ (Real.sqrt (P.bulkHessian y)*‖P.bulkGradient y‖)*Z y := by
      have hy₁ : ‖y‖=1 := by simpa only [mem_sphere,dist_zero_right] using (Separation.region_subset M c s hys).1
      rw [eqOn_glueSphereRegions H s hys,bulkHessian,eqOn_glueSphereRegions _ s hys,
        bulkGradient,eqOn_glueSphereRegions _ s hys,← hNorm y hy₁]
      change -roundHessian (P.f s) y (sphereProjectedGradient (P.f s) y) (Y y) ≤
        Real.sqrt (sphereHessianSquared (P.f s) y)*‖gradient (P.f s) y‖*‖Y y‖
      have h := normal_chain_roundHessian_action_le (u := sphereProjectedGradient (P.f s) y) (v := Y y)
        hy₁ ((P.fSmooth s y (subset_closure hys)).of_le (by simp))
        (Eventually.of_forall (P.fEuler s)) (inner_sphereProjectedGradient_position hy₁)
        ((real_inner_comm _ _).trans (bessel_trace_sphere_cutoff_tangent (x:E (n+2)) y hy₁ b))
      rw [sphereProjectedGradient_eq_gradient_of_radialDerivative_eq_zero (P.fEuler s y)] at h ⊢
      exact (neg_le_abs _).trans h
    exact hy.elim (ho false) (ho true)
  -- The signed boundary source is bounded by the true tangential charge.
  have hAbsD : -(∫ y,P.b y*⟪surfaceGradient M P.a y,Y y⟫_ℝ ∂surfaceMeasure M) ≤
      ∫ y,(|P.b y| *‖surfaceGradient M P.a y‖)*Z y ∂surfaceMeasure M := by
    rw [← integral_neg]
    refine integral_mono_ae ((surface_integrable_of_continuousOn hM
      (P.hb.continuous.continuousOn.mul ((continuousOn_surfaceGradient hM.2.2.2.1 (P.ha.of_le (by simp))).inner
        hY.continuous.continuousOn))).neg) hD ?_
    filter_upwards [ae_restrict_mem (μ:=(μHE[n] : Measure (E (n+2)))) hM.1.measurableSet] with y hy
    change -(P.b y*⟪surfaceGradient M P.a y,Y y⟫_ℝ) ≤ _
    calc
      _ ≤ |P.b y*⟪surfaceGradient M P.a y,Y y⟫_ℝ| := neg_le_abs _
      _ ≤ |P.b y| *(‖surfaceGradient M P.a y‖*‖Y y‖) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ = _ := by rw [hNorm y (hM.2.2.1 y hy)]; ring
  change (n:ℝ)*(∫ y,A y ∂P.bulkEnergy)-(∫ y,B y ∂P.bulkEnergy) ≤ ∫ y,Z y ∂P.divergenceMass
  rw [bulkEnergy,divergenceMass,integral_add_measure,divergenceVolume,divergenceBoundary,
    normal_chain_density_integral _ _ _ P.gradient_energy_integrable.aemeasurable (ae_of_all _ fun _=>sq_nonneg _),
    normal_chain_density_integral _ _ _ P.gradient_energy_integrable.aemeasurable (ae_of_all _ fun _=>sq_nonneg _),
    normal_chain_density_integral _ _ _ P.divergence_volume_integrable.aemeasurable (ae_of_all _ fun _=>by positivity),
    normal_chain_density_integral _ _ _ P.divergence_boundary_integrable.aemeasurable (ae_of_all _ fun _=>by positivity)]
  · have hAI : Integrable (fun y=>‖P.bulkGradient y‖^2*A y) (sphereVolume n) := by
      obtain ⟨C',hC'⟩ := (isCompact_sphere (0:E (n+2)) 1 |>.image (continuous_abs.comp hA)).bddAbove
      exact P.gradient_energy_integrable.mul_bdd hA.aestronglyMeasurable
        (by
          rw [bessel_trace_sphere_volume_eq]
          exact (ae_restrict_mem isClosed_sphere.measurableSet).mono (fun y hy=>by
            simpa only [Function.comp_apply,Real.norm_eq_abs] using hC' ⟨y,hy,rfl⟩))
    have hBI : Integrable (fun y=>‖P.bulkGradient y‖^2*B y) (sphereVolume n) := by
      obtain ⟨C',hC'⟩ := (isCompact_sphere (0:E (n+2)) 1 |>.image (continuous_abs.comp hB')).bddAbove
      exact P.gradient_energy_integrable.mul_bdd hB'.aestronglyMeasurable
        (by
          rw [bessel_trace_sphere_volume_eq]
          exact (ae_restrict_mem isClosed_sphere.measurableSet).mono (fun y hy=>by
            simpa only [Function.comp_apply,Real.norm_eq_abs] using hC' ⟨y,hy,rfl⟩))
    have hEq : (n:ℝ)*(∫ y,‖P.bulkGradient y‖^2*A y ∂sphereVolume n) -
        (∫ y,‖P.bulkGradient y‖^2*B y ∂sphereVolume n) =
        ∫ y,‖P.bulkGradient y‖^2*((n:ℝ)*A y-B y) ∂sphereVolume n := by
      rw [← integral_const_mul,← integral_sub (hAI.const_mul _) hBI]
      exact integral_congr_ae (ae_of_all _ fun y=>by change (n:ℝ)*(‖P.bulkGradient y‖^2*A y)-_= _;ring)
    rw [hEq]
    exact hSigned.trans (by linarith only [hAbsH,hAbsD])
  · exact (integrable_withDensity_iff_integrable_smul₀' P.divergence_volume_integrable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)).mpr
      (hV.congr (ae_of_all _ fun y=>by
        change (Real.sqrt (P.bulkHessian y)*‖P.bulkGradient y‖)*Z y =
          (ENNReal.ofReal (Real.sqrt (P.bulkHessian y)*‖P.bulkGradient y‖)).toReal • Z y
        rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul]))
  · exact (integrable_withDensity_iff_integrable_smul₀' P.divergence_boundary_integrable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)).mpr
      (hD.congr (ae_of_all _ fun y=>by
        change (|P.b y| *‖surfaceGradient M P.a y‖)*Z y =
          (ENNReal.ofReal (|P.b y| *‖surfaceGradient M P.a y‖)).toReal • Z y
        rw [ENNReal.toReal_ofReal (by positivity),smul_eq_mul]))

end NormalChainPhysicalPair

end YauGap.Spectral
