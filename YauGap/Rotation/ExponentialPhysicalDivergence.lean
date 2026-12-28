module
public import YauGap.Rotation.ExponentialNormalizedStokes
public import YauGap.Hodge.WeakConstantGradientCharge

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace MeasureTheory ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V
local notation "vol" => YauGap.Harmonic.sphereVolume n

/-- Genuine weak regular-Hessian divergence in the same normalized
volume and surface measures as the Haar averages. -/
theorem normalized_poisson_weak_divergence {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {f:Bool→V→ℝ}(hf:∀s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q)
    (hE:∀s q,q∈closure (YauGap.Separation.region M c s)→∀ᶠ y in 𝓝 q,fderiv ℝ (f s) y y=0)
    {d:ℝ}(hL:∀s q,q∈YauGap.Separation.region M c s→Laplacian.laplacian (f s) q=d)
    {a b:V→ℝ}(ha:ContDiff ℝ ∞ a)(hb:ContDiff ℝ ∞ b)
    (hTrace:∀s,EqOn (f s) a M)(hCharge:EqOn b (sphereTraceCharge M c f) M)
    {Y:V→V}(hY:ContDiff ℝ ∞ Y)(hYt:∀q,‖q‖=1→⟪q,Y q⟫_ℝ=0):
    (∫x:S,⟪covariantCoordinates (poissonTensorField M c f x),covariantCoordinates (covariantDerivative Y x)⟫_ℝ∂ρ)+
      (n:ℝ)*(∫x:S,⟪poissonVectorField M c f x,Y x⟫_ℝ∂ρ)=
        ∫x:S,⟪physicalSurfaceGradient M b x,Y x⟫_ℝ∂sphericalSurfaceMeasure M:=by
  let T(q:V):ℝ:=⟪covariantCoordinates (glueSphereRegions M c
    (fun s=>covariantDerivative (gradient (f s))) q),covariantCoordinates (covariantDerivative Y q)⟫_ℝ
  let P(q:V):ℝ:=⟪glueSphereRegions M c (fun s=>radialTangentField (gradient (f s))) q,Y q⟫_ℝ
  let J(q:V):ℝ:=⟪surfaceGradient M b q,Y q⟫_ℝ
  obtain ⟨Q,hQ,hQe⟩:=covariantDerivative_smooth_extension hY
  have hVolAe:∀ᵐ q ∂vol,q∈sphere (0:V) 1:=by
    rw [sphereVolume_eq_hausdorff_restrict]
    exact ae_restrict_mem isClosed_sphere.measurableSet
  have hI₁:Integrable T vol:=by
    refine (poisson_fullTensor_bulk_integrable hM hc hf hQ).1.congr ?_
    filter_upwards [hVolAe] with q hq
    have h:=hQe ⟨q,hq⟩
    change Q q=covariantDerivative Y q at h
    change ⟪covariantCoordinates (glueSphereRegions M c (fun s=>covariantDerivative (gradient (f s))) q),
      covariantCoordinates (Q q)⟫_ℝ=T q
    rw [h]
  have hPC(s:Bool):ContinuousOn (fun q=>⟪radialTangentField (gradient (f s)) q,Y q⟫_ℝ)
      (closure (YauGap.Separation.region M c s)):=by
    intro q hq
    have hqS:q∈sphere (0:V) 1:=closure_minimal ((YauGap.Separation.region_subset M c s).trans sdiff_subset) isClosed_sphere hq
    have hq1:‖q‖=1:=mem_sphere_zero_iff_norm.mp hqS
    have hq0:q≠0:=by intro h; simp [h] at hq1
    have h:ContDiffAt ℝ ∞ (radialTangentField (gradient (f s))) q:=by
      apply contDiffAt_radialTangentField hq0
      rw [radialRetraction_eq_self_of_norm_eq_one hq1]
      exact contDiffAt_sphereGradient_of_contDiffAt (hf s q hq)
    exact (h.continuousAt.inner hY.continuous.continuousAt).continuousWithinAt
  have hI₂:Integrable P vol:=by
    have H:=integrableOn_glueSphereRegions hM hc hPC
    rw [IntegrableOn,restrict_sphere_sdiff_hypersurface hM,←sphereVolume_eq_hausdorff_restrict] at H
    refine H.congr ?_
    apply ae_of_all
    intro q
    unfold P glueSphereRegions Set.piecewise
    split <;> rfl
  have hI₃:Integrable J (surfaceMeasure M):=surface_integrable_of_continuousOn hM
    ((continuousOn_surfaceGradient hM.2.2.2.1 (hb.of_le (by simp))).inner hY.continuous.continuousOn)
  have hW:=weak_regularHessian_gradientCharge_constant hM hc hf hE hL ha hb hTrace hCharge
    (Y:=fun _=>Y) (fun _ _ _=>hY.contDiffAt) (fun _ _=>rfl)
  rw [restrict_sphere_sdiff_hypersurface hM,←sphereVolume_eq_hausdorff_restrict] at hW
  have hEq:(∫q,T q+(n:ℝ)*P q∂vol)=∫q,J q∂surfaceMeasure M:=by
    calc
      _=∫q,glueSphereRegions M c
        (fun s q=>covariantTensorPair (gradient (f s)) Y q+
          (n:ℝ)*⟪radialTangentField (gradient (f s)) q,radialTangentField Y q⟫_ℝ) q∂vol:=by
        apply integral_congr_ae
        filter_upwards [hVolAe] with q hq
        have hq1:‖q‖=1:=mem_sphere_zero_iff_norm.mp hq
        have hYeq:=radialTangentField_of_tangent_on_sphere hq1 (hYt q hq1)
        unfold T P glueSphereRegions Set.piecewise
        split <;> dsimp only <;> rw [covariantTensorPair_eq_inner,hYeq]
      _=∫q,⟪surfaceGradient M b q,radialTangentField Y q⟫_ℝ∂surfaceMeasure M:=hW
      _=∫q,J q∂surfaceMeasure M:=by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with q hq
        have hq1:=hM.2.2.1 q hq
        rw [radialTangentField_of_tangent_on_sphere hq1 (hYt q hq1)]
  rw [integral_add hI₁ (hI₂.const_mul (n:ℝ)),integral_const_mul] at hEq
  have hJnorm:(∫ x:S,⟪physicalSurfaceGradient M b x,Y x⟫_ℝ∂sphericalSurfaceMeasure M)=
      ∫x:S,J x∂sphericalSurfaceMeasure M:=by
    apply integral_congr_ae
    filter_upwards [sphericalSurfaceMeasure_ae hM] with x hx
    unfold physicalSurfaceGradient J
    rw [if_pos hx]
  rw [hJnorm,integral_sphericalSurfaceMeasure_ae hM J hI₃.aestronglyMeasurable]
  change (∫x:S,T x∂ρ)+(n:ℝ)*(∫x:S,P x∂ρ)=_
  rw [integral_sphericalProbability_ambient_ae T hI₁.aestronglyMeasurable,
    integral_sphericalProbability_ambient_ae P hI₂.aestronglyMeasurable,←hEq]
  ring

end YauGap.Rotation
