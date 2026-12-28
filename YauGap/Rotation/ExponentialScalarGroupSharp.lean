module
public import YauGap.Rotation.ExponentialScalarGroupPoisson
public import YauGap.Rotation.ExponentialSharpApproxLimit

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

set_option maxHeartbeats 1000000 in
theorem poisson_group_scalar_sharp {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {f:Bool→V→ℝ}(hf:∀s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q)
    (hE:∀s q,q∈closure (YauGap.Separation.region M c s)→∀ᶠ y in 𝓝 q,fderiv ℝ (f s) y y=0)
    {d:ℝ}(hL:∀s q,q∈YauGap.Separation.region M c s→Laplacian.laplacian (f s) q=d)
    {a₀ b Lb:V→ℝ}(hb:ContDiff ℝ ∞ b)(hLb:ContDiff ℝ ∞ Lb)(hΔ:YauGap.Green.IsLaplacian M b Lb)
    (hTrace:∀s,EqOn (f s) a₀ M)(hCharge:EqOn b (sphereTraceCharge M c f) M)
    {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {t:ℝ}(Q:SharpShortHaarApprox μ t):
    let m:=sphericalSurfaceMeasure M
    let u:=poissonScalarField M c f
    let p:=poissonVectorField M c f
    let J:=physicalSurfaceGradient M b
    let I:=shortHaarProbability μ t
    (∫U:G,∫x:S,⟪p x,rotateSphereVector U⁻¹ p x⟫_ℝ∂ρ∂I)+d*(∫x:S,u x∂ρ)=
      (∫U:G,∫x:S,b x*u (rotationEvaluation x U)∂m∂I) ∧
    (∫U:G,∫x:S,⟪J x,rotateSphereVector U⁻¹ p x⟫_ℝ∂m∂I)=
      -(∫U:G,∫x:S,Lb x*u (rotationEvaluation x U)∂m∂I):=by
  dsimp only
  let m:=sphericalSurfaceMeasure M
  let u:=poissonScalarField M c f
  let p:=poissonVectorField M c f
  let J:=physicalSurfaceGradient M b
  let I:=shortHaarProbability μ t
  letI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
  obtain ⟨hp,_,C,hC,hCB⟩:=physical_poisson_chamber_bounds hM hc hf
  obtain ⟨hu,E,hE0,hUB⟩:=poissonScalar_measurable_bounded hM hc hf
  obtain ⟨hJ,C',hC',hJB⟩:=physicalSurfaceGradient_measurable_bounded hM hb
  obtain ⟨F,_,hbB⟩:=continuous_sphere_bounded (hb.continuous.comp continuous_subtypeVal)
  obtain ⟨F',_,hLbB⟩:=continuous_sphere_bounded (hLb.continuous.comp continuous_subtypeVal)
  let pcorr(U:G):ℝ:=∫x:S,⟪p x,rotateSphereVector U⁻¹ p x⟫_ℝ∂ρ
  let Jcorr(U:G):ℝ:=∫x:S,⟪J x,rotateSphereVector U⁻¹ p x⟫_ℝ∂m
  let bcorr(U:G):ℝ:=∫x:S,b x*u (rotationEvaluation x U)∂m
  let Lcorr(U:G):ℝ:=∫x:S,Lb x*u (rotationEvaluation x U)∂m
  have hpi:Integrable pcorr μ:=by
    have H:=(smoothVolume_vector_pair_groupFirst μ (D:=fun _=>1) continuous_const hp hp (fun x=>(hCB x).1) (fun x=>(hCB x).1)).1
    simpa only [one_mul] using H
  have hJi:Integrable Jcorr μ:=by
    have H:=(smoothSurface_vector_pair_groupFirst hw haw (μ:=μ) (ν:=ν) m (D:=fun _=>1) continuous_const hJ hp
      (A:=max C' C) (fun x=>(hJB x).trans (le_max_left _ _)) (fun x=>(hCB x).1.trans (le_max_right _ _))).1
    simpa only [one_mul] using H
  have hbi:Integrable bcorr μ:=by
    have H:=(smoothVolume_scalar_surface_pair μ m (D:=fun _=>1) continuous_const (fun _=>rfl) hu
      (hb.continuous.comp continuous_subtypeVal).measurable (C:=max E F)
      (fun x=>(hUB x).trans (le_max_left _ _)) (fun x=>(hbB x).trans (le_max_right _ _))).1
    simpa only [one_mul,Function.comp_apply,bcorr,u] using H
  have hLi:Integrable Lcorr μ:=by
    have H:=(smoothVolume_scalar_surface_pair μ m (D:=fun _=>1) continuous_const (fun _=>rfl) hu
      (hLb.continuous.comp continuous_subtypeVal).measurable (C:=max E F')
      (fun x=>(hUB x).trans (le_max_left _ _)) (fun x=>(hLbB x).trans (le_max_right _ _))).1
    simpa only [one_mul,Function.comp_apply,Lcorr,u] using H
  let A(i:ℕ):ℝ:=(∫U:G,Q.groupDensity i U*pcorr U∂μ)+d*(∫x:S,u x∂ρ)
  let B'(i:ℕ):ℝ:=∫U:G,Q.groupDensity i U*bcorr U∂μ
  let C₁(i:ℕ):ℝ:=∫U:G,Q.groupDensity i U*Jcorr U∂μ
  let C₂(i:ℕ):ℝ:= -(∫U:G,Q.groupDensity i U*Lcorr U∂μ)
  have hEq(i:ℕ):A i=B' i∧C₁ i=C₂ i:=
    poisson_group_scalar_smoothed hM hc hf hE hL hb hLb hΔ hTrace hCharge hw haw (μ:=μ) (ν:=ν)
      (Q.density_smooth i) (Q.density_mass i) (Q.density_symm i)
  have hA:Tendsto A atTop (𝓝 ((∫U,pcorr U∂I)+d*(∫x:S,u x∂ρ))):=(Q.integral_shortHaar_limit pcorr hpi).add_const _
  have hB:Tendsto B' atTop (𝓝 (∫U,bcorr U∂I)):=Q.integral_shortHaar_limit bcorr hbi
  have hC₁:Tendsto C₁ atTop (𝓝 (∫U,Jcorr U∂I)):=Q.integral_shortHaar_limit Jcorr hJi
  have hC₂:Tendsto C₂ atTop (𝓝 (-(∫U,Lcorr U∂I))):=(Q.integral_shortHaar_limit Lcorr hLi).neg
  rw [funext fun i=>(hEq i).1] at hA
  rw [funext fun i=>(hEq i).2] at hC₁
  exact ⟨tendsto_nhds_unique hA hB,tendsto_nhds_unique hC₁ hC₂⟩

end YauGap.Rotation
