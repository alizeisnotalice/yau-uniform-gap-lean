module

public import YauGap.Spectral.NormalChainChainPairLimit

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent YauGap.Hodge

namespace YauGap.Spectral

variable {n : ℕ} {M : Set (E (n+2))} {c : Separation.Round n → Bool}
variable {hM : Hypersurface M} {hc : Separation.GlobalSides (Separation.wall M) c}
variable {r : ℝ} {g q : testSpace hM}

/-- Actual signed radial bound at the normalized pair. Only the regular
Hessian volume source is replaced by its absolute variation budget;
the signed boundary source is preserved for chainpair passage. -/
theorem normal_chain_physical_signed_radial (P : NormalChainPhysicalPair hM hc r g q) (hr : 0<r)
    (x : BesselTraceSphere (E (n+2))) (b : ℝ→ℝ) (hb : ContDiff ℝ ∞ b)
    (hs : tsupport b ⊆ Ioo 0 (Real.pi/2)) (hB : ∀ t,b t∈Icc 0 1) (C : ℝ)
    (hC : ∀ y,‖y‖=1→‖besselTraceSphereCutoff (x:E (n+2)) b y‖≤C) :
    let η := normalChainSphericalMeasure P.bulkEnergy
    (n:ℝ)*(∫ t,Real.cos t*normalChainRadialCutoff b t ∂besselTraceRadialPush η x) -
      (∫ t,Real.sin t*b t ∂besselTraceRadialPush η x) ≤
      -(∫ y,P.b y*⟪surfaceGradient M P.a y,besselTraceSphereCutoff (x:E (n+2)) b y⟫_ℝ ∂surfaceMeasure M) +
        C*P.divergenceVolume.real univ := by
  let ρ y := normalChainAngularRadius (x:E (n+2)) y
  let Y := besselTraceSphereCutoff (x:E (n+2)) b
  let A y := Real.cos (ρ y)*normalChainRadialCutoff b (ρ y)
  let B₁ y := Real.sin (ρ y)*b (ρ y)
  have hx : ‖(x:E (n+2))‖=1 := by simpa only [mem_sphere,dist_zero_right] using x.property
  have hY : ContDiff ℝ ∞ Y := bessel_trace_sphere_cutoff_smooth _ hb hs
  let H s y := roundHessian (P.f s) y (sphereProjectedGradient (P.f s) y) (Y y)
  have hSigned := normal_chain_bulk_radial_signed hM hc P.fSmooth
    (fun s _ _=>Eventually.of_forall (P.fEuler s)) P.fHarmonic
    ((contDiff_const.mul P.ha : ContDiff ℝ ∞ (fun y=>(Real.sqrt r)⁻¹*P.a y)).differentiable (by simp))
    P.fTrace P.fCharge (x:E (n+2)) hx hb hs (fun t=>(hB t).1)
  have hEqG : glueSphereRegions M c (sphereProjectedGradient ∘ P.f) = P.bulkGradient := by
    funext y
    by_cases hy : y∈Separation.region M c false <;>
      simp [NormalChainPhysicalPair.bulkGradient,glueSphereRegions,hy,
        sphereProjectedGradient_eq_gradient_of_radialDerivative_eq_zero (P.fEuler _ y)]
  rw [hEqG] at hSigned
  change (∫ y,‖P.bulkGradient y‖^2*((n:ℝ)*A y-B₁ y) ∂sphereVolume n) ≤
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
      C*P.divergenceVolume.real univ := by
    rw [NormalChainPhysicalPair.divergenceVolume,normal_chain_density_mass_real _ _ P.divergence_volume_integrable
      (ae_of_all _ fun _=>by positivity),← integral_const_mul,← integral_neg]
    refine integral_mono_ae hHI.neg (P.divergence_volume_integrable.const_mul C) ?_
    filter_upwards [normal_chain_ae_chamber (c:=c) hM] with y hy
    have ho (s : Bool) (hys : y∈Separation.region M c s) :
        -glueSphereRegions M c H y ≤ C*(Real.sqrt (P.bulkHessian y)*‖P.bulkGradient y‖) := by
      have hy₁ : ‖y‖=1 := by simpa only [mem_sphere,dist_zero_right] using (Separation.region_subset M c s hys).1
      rw [eqOn_glueSphereRegions H s hys,NormalChainPhysicalPair.bulkHessian,eqOn_glueSphereRegions _ s hys,
        NormalChainPhysicalPair.bulkGradient,eqOn_glueSphereRegions _ s hys]
      change -roundHessian (P.f s) y (sphereProjectedGradient (P.f s) y) (Y y) ≤
        C*(Real.sqrt (sphereHessianSquared (P.f s) y)*‖gradient (P.f s) y‖)
      have h := normal_chain_roundHessian_action_le (u:=sphereProjectedGradient (P.f s) y) (v:=Y y)
        hy₁ ((P.fSmooth s y (subset_closure hys)).of_le (by simp))
        (Eventually.of_forall (P.fEuler s)) (inner_sphereProjectedGradient_position hy₁)
        ((real_inner_comm _ _).trans (bessel_trace_sphere_cutoff_tangent (x:E (n+2)) y hy₁ b))
      rw [sphereProjectedGradient_eq_gradient_of_radialDerivative_eq_zero (P.fEuler s y)] at h ⊢
      exact (neg_le_abs _).trans (h.trans ((mul_le_mul_of_nonneg_left (hC y hy₁) (by positivity)).trans_eq (mul_comm _ _)))
    exact hy.elim (ho false) (ho true)
  have hCut := (normal_chain_radial_cutoff_smooth hb hs).1.continuous
  have hρ : Continuous ρ := Real.continuous_arccos.comp (continuous_const.inner continuous_id)
  have hA : Continuous A := (Real.continuous_cos.comp hρ).mul (hCut.comp hρ)
  have hB' : Continuous B₁ := (Real.continuous_sin.comp hρ).mul (hb.continuous.comp hρ)
  have hInt (F : E (n+2)→ℝ) (hF : Continuous F) :
      Integrable (fun y=>‖P.bulkGradient y‖^2*F y) (sphereVolume n) := by
    obtain ⟨C',hC'⟩ := (isCompact_sphere (0:E (n+2)) 1 |>.image (continuous_abs.comp hF)).bddAbove
    exact P.gradient_energy_integrable.mul_bdd hF.aestronglyMeasurable
      (by rw [bessel_trace_sphere_volume_eq]
          exact (ae_restrict_mem isClosed_sphere.measurableSet).mono (fun y hy=>by
            simpa only [Function.comp_apply,Real.norm_eq_abs] using hC' ⟨y,hy,rfl⟩))
  have hQ (l : ℝ→ℝ) (hl : Measurable l) :
      (∫ t,l t ∂besselTraceRadialPush (normalChainSphericalMeasure P.bulkEnergy) x)=
        ∫ y,‖P.bulkGradient y‖^2*l (ρ y) ∂sphereVolume n := by
    rw [normal_chain_sphere_radial_integral P.bulkEnergy P.bulkEnergy_support x l hl,
      NormalChainPhysicalPair.bulkEnergy,normal_chain_density_integral _ _ _
        P.gradient_energy_integrable.aemeasurable (ae_of_all _ fun _=>sq_nonneg _)]
  have hAmeas : Measurable (fun t:ℝ=>Real.cos t*normalChainRadialCutoff b t) :=
    (Real.continuous_cos.mul hCut).measurable
  have hBmeas : Measurable (fun t:ℝ=>Real.sin t*b t) :=
    (Real.continuous_sin.mul hb.continuous).measurable
  change (n:ℝ)*(∫ t,Real.cos t*normalChainRadialCutoff b t ∂
    besselTraceRadialPush (normalChainSphericalMeasure P.bulkEnergy) x) -
    (∫ t,Real.sin t*b t ∂besselTraceRadialPush (normalChainSphericalMeasure P.bulkEnergy) x) ≤ _
  rw [hQ _ hAmeas,hQ _ hBmeas]
  change (n:ℝ)*(∫ y,‖P.bulkGradient y‖^2*A y ∂sphereVolume n) -
        (∫ y,‖P.bulkGradient y‖^2*B₁ y ∂sphereVolume n) ≤ _
  have hEq : (n:ℝ)*(∫ y,‖P.bulkGradient y‖^2*A y ∂sphereVolume n) -
        (∫ y,‖P.bulkGradient y‖^2*B₁ y ∂sphereVolume n) =
        ∫ y,‖P.bulkGradient y‖^2*((n:ℝ)*A y-B₁ y) ∂sphereVolume n := by
    rw [← integral_const_mul,← integral_sub ((hInt A hA).const_mul _) (hInt B₁ hB')]
    exact integral_congr_ae (ae_of_all _ fun y=>by change (n:ℝ)*(‖P.bulkGradient y‖^2*A y)-_= _;ring)
  rw [hEq]
  linarith only [hSigned,hAbsH]

end YauGap.Spectral
