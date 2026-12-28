module
public import YauGap.Rotation.ExponentialPoissonChargeMass
public import YauGap.Rotation.SurfaceDivergence

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

theorem normalized_surface_divergence_ibp {M:Set V}(hM:Hypersurface M)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {P:V→V}(hP:ContDiff ℝ ∞ P)(hPt:∀q,‖q‖=1→⟪q,P q⟫_ℝ=0){b:V→ℝ}(hb:ContDiff ℝ ∞ b):
    (∫x:S,b x*(traceCLM n (covariantDerivative P x)-
      ⟪physicalSurfaceNormal M c x,covariantDerivative P x (physicalSurfaceNormal M c x)⟫_ℝ)
      ∂sphericalSurfaceMeasure M)=
      -(∫x:S,⟪physicalSurfaceGradient M b x,P x⟫_ℝ∂sphericalSurfaceMeasure M):=by
  let N(q:V):V:=outwardSphereNormal M c q
  let F(q:V):ℝ:=b q*(traceCLM n (covariantDerivative P q)-⟪N q,covariantDerivative P q (N q)⟫_ℝ)
  let J(q:V):ℝ:=⟪surfaceGradient M b q,radialTangentField P q⟫_ℝ
  have hSub:M⊆sphere (0:V) 1:=fun q hq=>mem_sphere_zero_iff_norm.mpr (hM.2.2.1 q hq)
  have hN:ContinuousOn N M:=continuousOn_outwardSphereNormal hM hc
  have hC:ContinuousOn (covariantDerivative P) M:=(covariantDerivative_continuousOn_sphere hP).mono hSub
  have hF:Integrable F (surfaceMeasure M):=surface_integrable_of_continuousOn hM
    (hb.continuous.continuousOn.mul (((traceCLM n).continuous.comp_continuousOn hC).sub (hN.inner (hC.clm_apply hN))))
  have hJ:Integrable J (surfaceMeasure M):=surface_integrable_of_continuousOn hM
    ((continuousOn_surfaceGradient hM.2.2.2.1 (hb.of_le (by simp))).inner
      ((hP.continuous.continuousOn).congr (fun q hq=>radialTangentField_of_tangent_on_sphere
        (hM.2.2.1 q hq) (hPt q (hM.2.2.1 q hq)))))
  have hW:=surface_divergence_ibp hM hc hP hb
  change (∫q,F q∂surfaceMeasure M)=-(∫q,J q∂surfaceMeasure M) at hW
  have hL:(∫x:S,b x*(traceCLM n (covariantDerivative P x)-
      ⟪physicalSurfaceNormal M c x,covariantDerivative P x (physicalSurfaceNormal M c x)⟫_ℝ)
      ∂sphericalSurfaceMeasure M)=∫x:S,F x∂sphericalSurfaceMeasure M:=by
    apply integral_congr_ae
    filter_upwards [sphericalSurfaceMeasure_ae hM] with x hx
    unfold physicalSurfaceNormal F N
    rw [if_pos hx]
  have hR:(∫x:S,⟪physicalSurfaceGradient M b x,P x⟫_ℝ∂sphericalSurfaceMeasure M)=
      ∫x:S,J x∂sphericalSurfaceMeasure M:=by
    apply integral_congr_ae
    filter_upwards [sphericalSurfaceMeasure_ae hM] with x hx
    unfold physicalSurfaceGradient J
    rw [if_pos hx,radialTangentField_of_tangent_on_sphere (mem_sphere_zero_iff_norm.mp x.property)
      (hPt x (mem_sphere_zero_iff_norm.mp x.property))]
  rw [hL,hR,integral_sphericalSurfaceMeasure_ae hM F hF.aestronglyMeasurable,
    integral_sphericalSurfaceMeasure_ae hM J hJ.aestronglyMeasurable,hW]
  ring

end YauGap.Rotation
