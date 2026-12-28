module
public import YauGap.Rotation.ExponentialAngularContraction
public import YauGap.Rotation.ExponentialSurfaceStokesNormalized

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

set_option maxHeartbeats 1000000 in
/-- Integrating the true trace-complement against an averaged Hessian jump.
Minimality is used only in the actual physical surface Stokes identity. -/
theorem mixed_surface_pair {M:Set V}(hM:Hypersurface M)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {b:V→ℝ}(hb:ContDiff ℝ ∞ b){d:ℝ}(hMass:∫x:S,b x∂sphericalSurfaceMeasure M=d)
    {P:V→V}{R A':V→B}(hP:ContDiff ℝ ∞ P)(hR:ContDiff ℝ ∞ R)(hA':ContDiff ℝ ∞ A')
    (hPt:∀q,‖q‖=1→⟪q,P q⟫_ℝ=0)(hRad:∀x:S,R x (x:V)=0)
    (hTrace:∀x:S,traceCLM n (R x)=d)(hA:∀x:S,A' x=R x-covariantDerivative P x):
    (∫x:S,⟪covariantCoordinates (chargeTraceComplement (fun y:S=>b y) (physicalSurfaceNormal M c) x),
      covariantCoordinates (A' x)⟫_ℝ∂sphericalSurfaceMeasure M)=
      d^2-(∫x:S,⟪covariantCoordinates (physicalSurfaceTensor M c b x),covariantCoordinates (R x)⟫_ℝ
        ∂sphericalSurfaceMeasure M)+∫x:S,⟪physicalSurfaceGradient M b x,P x⟫_ℝ∂sphericalSurfaceMeasure M:=by
  let m:=sphericalSurfaceMeasure M
  let N:=physicalSurfaceNormal M c
  let F(x:S):ℝ:=d*b x
  let J(x:S):ℝ:=⟪covariantCoordinates (physicalSurfaceTensor M c b x),covariantCoordinates (R x)⟫_ℝ
  let L(x:S):ℝ:=b x*(traceCLM n (covariantDerivative P x)-⟪N x,covariantDerivative P x (N x)⟫_ℝ)
  haveI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
  letI:CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hF:Integrable F m:=((hb.continuous.comp continuous_subtypeVal).const_mul d).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨Q,hQ,hQe⟩:=covariantDerivative_smooth_extension hP
  obtain ⟨hn,hNu⟩:=physicalSurfaceNormal_measurable_unit hM hc
  obtain ⟨hA0,C,_,hAB⟩:=physicalSurfaceTensor_measurable_bounded hM hc hb.continuous
  obtain ⟨K,_,hRB⟩:=continuous_sphere_bounded (hR.continuous.comp continuous_subtypeVal)
  obtain ⟨H,_,hQB⟩:=continuous_sphere_bounded (hQ.continuous.comp continuous_subtypeVal)
  obtain ⟨H',_,hbB⟩:=continuous_sphere_bounded (hb.continuous.comp continuous_subtypeVal)
  have hJ:Integrable J m:=by
    let W(x:S):B×B:=(physicalSurfaceTensor M c b x,R x)
    let F(p:B×B):ℝ:=⟪covariantCoordinates p.1,covariantCoordinates p.2⟫_ℝ
    have hW:Measurable W:=hA0.prodMk (hR.continuous.comp continuous_subtypeVal).measurable
    have hWB(x:S):‖W x‖≤max C K:=max_le ((hAB _).trans (le_max_left _ _)) ((hRB _).trans (le_max_right _ _))
    have hF:Continuous F:=(covariantCoordinates_continuous.comp continuous_fst).inner (covariantCoordinates_continuous.comp continuous_snd)
    exact integrable_continuous_comp_bounded (m:=m) hW hWB hF
  have hL:Integrable L m:=by
    let Z(x:S):ℝ×(B×V):=(b x,(Q x,N x))
    let F(p:ℝ×(B×V)):ℝ:=p.1*(traceCLM n p.2.1-⟪p.2.2,p.2.1 p.2.2⟫_ℝ)
    have hZ:Measurable Z:=(hb.continuous.comp continuous_subtypeVal).measurable.prodMk
      ((hQ.continuous.comp continuous_subtypeVal).measurable.prodMk hn)
    have hZB(x:S):‖Z x‖≤max H' (max H 1):=max_le ((hbB _).trans (le_max_left _ _))
      (max_le ((hQB _).trans ((le_max_left _ _).trans (le_max_right _ _))) ((hNu x).le.trans ((le_max_right _ _).trans (le_max_right _ _))))
    have hF:Continuous F:=continuous_fst.mul (((traceCLM n).continuous.comp (continuous_fst.comp continuous_snd)).sub
      ((continuous_snd.comp continuous_snd).inner ((continuous_fst.comp continuous_snd).clm_apply (continuous_snd.comp continuous_snd))))
    refine (integrable_continuous_comp_bounded (m:=m) hZ hZB hF).congr ?_
    exact ae_of_all _ fun x=>by
      change b x*(traceCLM n (Q x)-⟪N x,Q x (N x)⟫_ℝ)=_
      rw [hQe]
  have hPoint(x:S):
      ⟪covariantCoordinates (chargeTraceComplement (fun y:S=>b y) N x),covariantCoordinates (A' x)⟫_ℝ=
      F x-J x-L x:=by
    have hDr:covariantDerivative P x (x:V)=0:=covariantDerivative_position P x
    rw [hA,chargeTraceComplement,covariantCoordinates_sub]
    have hs(r:ℝ)(Q:B):covariantCoordinates (r • Q)=r • covariantCoordinates Q:=by
      simpa only [covariantCoordinatesCLM_apply] using (covariantCoordinatesCLM (n:=n)).map_smul r Q
    rw [hs,real_inner_smul_left,inner_sub_right]
    rw [traceComplement_pair _ _ _ (hRad x),traceComplement_pair _ _ _ hDr,hTrace]
    unfold F J L physicalSurfaceTensor
    rw [covariantCoordinates_charge_rankOne_pair]
    ring
  have hSt:=normalized_surface_divergence_ibp hM hc hP hPt hb
  change (∫x:S,L x∂m)=-(∫x:S,⟪physicalSurfaceGradient M b x,P x⟫_ℝ∂m) at hSt
  have hLHS:(∫x:S,⟪covariantCoordinates (chargeTraceComplement (fun y:S=>b y) N x),covariantCoordinates (A' x)⟫_ℝ∂m)=
    ∫x:S,F x-J x-L x∂m:=integral_congr_ae (ae_of_all _ hPoint)
  rw [hLHS]
  change (∫x:S,(F-J) x-L x∂m)=_
  rw [integral_sub (hF.sub hJ) hL]
  change (∫x:S,F x-J x∂m)-(∫x:S,L x∂m)=_
  rw [integral_sub hF hJ,hSt]
  unfold F
  rw [integral_const_mul,hMass]
  change d*d-(∫x:S,⟪covariantCoordinates (physicalSurfaceTensor M c b x),covariantCoordinates (R x)⟫_ℝ∂m)-
    (-(∫x:S,⟪physicalSurfaceGradient M b x,P x⟫_ℝ∂m))=_
  ring

end YauGap.Rotation
