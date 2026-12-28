module
public import YauGap.Rotation.ExponentialSmoothedHessian
public import YauGap.Rotation.ExponentialDivSmoothTest
public import YauGap.Rotation.ExponentialSurfaceVectorTangent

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

theorem rotateVector_smooth (e:V≃ₗᵢ[ℝ]V){Y:V→V}(hY:ContDiff ℝ ∞ Y):
    ContDiff ℝ ∞ (rotateVector e Y):=
  e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    (hY.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff)

theorem rotateVector_sphere_tangent (e:V≃ₗᵢ[ℝ]V){Y:V→V}
    (hY:∀q,‖q‖=1→⟪q,Y q⟫_ℝ=0)(q:V)(hq:‖q‖=1):
    ⟪q,rotateVector e Y q⟫_ℝ=0:=by
  change ⟪q,e (Y (e.symm q))⟫_ℝ=0
  conv_lhs=>rw [←e.apply_symm_apply q]
  rw [e.inner_map_map]
  simpa only [e.apply_symm_apply] using hY (e.symm q) ((e.symm.norm_map _).trans hq)

theorem rotateSphereVector_inv_restrict (U:G)(Y:V→V)(y:S):
    rotateSphereVector U⁻¹ (fun x:S=>Y x) y=rotateVector (Unitary.linearIsometryEquiv U.1).symm Y y:=by
  rw [rotateSphereVector,inv_inv]
  rfl

theorem rotateSphereTensor_inv_covariant (U:G){Y:V→V}(hY:ContDiff ℝ ∞ Y)
    {Q:V→B}(hQ:∀x:S,Q x=covariantDerivative Y x)(y:S):
    rotateSphereTensor U⁻¹ (fun x:S=>Q x) y=
      covariantCoordinates (covariantDerivative (rotateVector (Unitary.linearIsometryEquiv U.1).symm Y) y):=by
  rw [rotateSphereTensor_inv_restrict]
  let e:=Unitary.linearIsometryEquiv U.1
  have hy0:(y:V)≠0:=by
    have hy:‖(y:V)‖=1:=mem_sphere_zero_iff_norm.mp y.property
    intro h; simp [h] at hy
  rw [covariantDerivative_rotate e.symm hY hy0]
  unfold rotateTensor
  have hy:‖e (y:V)‖=1:=(e.norm_map _).trans (mem_sphere_zero_iff_norm.mp y.property)
  have hq:=hQ ⟨e (y:V),mem_sphere_zero_iff_norm.mpr hy⟩
  change Q (e (y:V))=covariantDerivative Y (e (y:V)) at hq
  rw [LinearIsometryEquiv.symm_symm,hq]

theorem smoothedDivergence_pair {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    (m:Measure S)[IsFiniteMeasure m]{D:B→ℝ}(hD:Continuous D)
    {p J:S→V}{T:S→B}(hp:Measurable p)(hJ:Measurable J)(hT:Measurable T)
    {C:ℝ}(hpB:∀x,‖p x‖≤C)(hJB:∀x,‖J x‖≤C)(hTB:∀x,‖T x‖≤C)
    (hWeak:∀Y:V→V,ContDiff ℝ ∞ Y→(∀q,‖q‖=1→⟪q,Y q⟫_ℝ=0)→
      (∫y:S,⟪covariantCoordinates (T y),covariantCoordinates (covariantDerivative Y y)⟫_ℝ∂ρ)+
        (n:ℝ)*(∫y:S,⟪p y,Y y⟫_ℝ∂ρ)=∫y:S,⟪J y,Y y⟫_ℝ∂m)
    {Y:V→V}(hY:ContDiff ℝ ∞ Y)(hYt:∀q,‖q‖=1→⟪q,Y q⟫_ℝ=0):
    (∫x:S,⟪covariantCoordinates (covariantDerivative Y x),
      covariantCoordinates (smoothVolumeReceiver μ D smoothTensorAction T x)⟫_ℝ∂ρ)+
      (n:ℝ)*(∫x:S,⟪Y x,smoothVolumeReceiver μ D smoothVectorAction p x⟫_ℝ∂ρ)=
        ∫x:S,⟪Y x,smoothSurfaceReceiver ν w m D smoothVectorAction J x⟫_ℝ∂ρ:=by
  obtain ⟨Q,hQ,hQe⟩:=covariantDerivative_smooth_extension hY
  let g(x:S):B:=Q x
  let v(x:S):V:=Y x
  have hg:Continuous g:=hQ.continuous.comp continuous_subtypeVal
  have hv:Continuous v:=hY.continuous.comp continuous_subtypeVal
  obtain ⟨A,_,hgB⟩:=continuous_sphere_bounded hg
  obtain ⟨B',_,hgC⟩:=continuous_sphere_bounded (covariantCoordinates_continuous.comp hg)
  obtain ⟨E',_,hvB⟩:=continuous_sphere_bounded hv
  have h1:=smoothVolume_tensor_pair_groupFirst μ hD hT hg.measurable
    (A:=max C A) (fun x=>(hTB x).trans (le_max_left _ _)) (fun x=>(hgB x).trans (le_max_right _ _)) hgC
  have h2:=smoothVolume_vector_pair_groupFirst μ hD hp hv.measurable
    (A:=max C E') (fun x=>(hpB x).trans (le_max_left _ _)) (fun x=>(hvB x).trans (le_max_right _ _))
  have h3:=smoothSurface_vector_pair_groupFirst hw haw (μ:=μ) (ν:=ν) m hD hJ hv.measurable
    (A:=max C E') (fun x=>(hJB x).trans (le_max_left _ _)) (fun x=>(hvB x).trans (le_max_right _ _))
  simp_rw [←hQe]
  change (∫x:S,⟪covariantCoordinates (g x),covariantCoordinates (smoothVolumeReceiver μ D smoothTensorAction T x)⟫_ℝ∂ρ)+
    (n:ℝ)*(∫x:S,⟪v x,smoothVolumeReceiver μ D smoothVectorAction p x⟫_ℝ∂ρ)=
      ∫x:S,⟪v x,smoothSurfaceReceiver ν w m D smoothVectorAction J x⟫_ℝ∂ρ
  rw [h1.2,h2.2,h3.2,←integral_const_mul,←integral_add h1.1 (h2.1.const_mul (n:ℝ))]
  apply integral_congr_ae
  apply ae_of_all
  intro U
  let e:=Unitary.linearIsometryEquiv U.1
  have hW:=hWeak (rotateVector e.symm Y) (rotateVector_smooth e.symm hY)
    (rotateVector_sphere_tangent e.symm hYt)
  have hTeq(y:S):rotateSphereTensor U⁻¹ g y=covariantCoordinates (covariantDerivative (rotateVector e.symm Y) y):=
    rotateSphereTensor_inv_covariant U hY hQe y
  have hPeq(y:S):rotateSphereVector U⁻¹ v y=rotateVector e.symm Y y:=rotateSphereVector_inv_restrict U Y y
  simp_rw [hTeq,hPeq]
  rw [←hW]
  ring

set_option maxHeartbeats 1200000 in
/-- Genuine pointwise smoothed divergence. The smooth extensions are the
actual short-group-density averages selected by the receiver theorem. -/
theorem smoothedDivergence_identity {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    (m:Measure S)[IsFiniteMeasure m]{D:B→ℝ}(hD:ContDiff ℝ ∞ D)
    {p J:S→V}{T:S→B}(hp:Measurable p)(hJ:Measurable J)(hT:Measurable T)
    {C:ℝ}(hpB:∀x,‖p x‖≤C)(hJB:∀x,‖J x‖≤C)(hTB:∀x,‖T x‖≤C)
    (hWeak:∀Y:V→V,ContDiff ℝ ∞ Y→(∀q,‖q‖=1→⟪q,Y q⟫_ℝ=0)→
      (∫y:S,⟪covariantCoordinates (T y),covariantCoordinates (covariantDerivative Y y)⟫_ℝ∂ρ)+
        (n:ℝ)*(∫y:S,⟪p y,Y y⟫_ℝ∂ρ)=∫y:S,⟪J y,Y y⟫_ℝ∂m)
    {P K:V→V}{T':V→B}(hP:ContDiff ℝ ∞ P)(hK:ContDiff ℝ ∞ K)(hT':ContDiff ℝ ∞ T')
    (hPe:∀x:S,P x=smoothVolumeReceiver μ D smoothVectorAction p x)
    (hKe:∀x:S,K x=smoothSurfaceReceiver ν w m D smoothVectorAction J x)
    (hTe:∀x:S,T' x=smoothVolumeReceiver μ D smoothTensorAction T x)
    (hPt:∀q,‖q‖=1→⟪q,P q⟫_ℝ=0)
    (hKt:∀q,‖q‖=1→⟪q,K q⟫_ℝ=0)
    (hTt:∀q,‖q‖=1→∀u,⟪q,T' q u⟫_ℝ=0):
    ∀x:S,poissonFullTensorDiv T' x=(n:ℝ) • P x-K x:=by
  obtain ⟨D',hD',hDe⟩:=poissonFullTensorDiv_smooth_extension hT'
  let Y(q:V):V:=(n:ℝ) • P q-K q-D' q
  have hY:ContDiff ℝ ∞ Y:=by
    unfold Y
    exact ((contDiff_const (c:=(n:ℝ))).smul hP |>.sub hK).sub hD'
  have hYt(q:V)(hq:‖q‖=1):⟪q,Y q⟫_ℝ=0:=by
    let x:S:=⟨q,mem_sphere_zero_iff_norm.mpr hq⟩
    have hDeq:D' q=poissonFullTensorDiv T' q:=hDe x
    unfold Y
    rw [inner_sub_right,inner_sub_right,real_inner_smul_right,hPt q hq,hKt q hq,hDeq,
      poissonFullTensorDiv_tangent T' q hq,mul_zero,sub_zero,sub_zero]
  have hPair:=smoothedDivergence_pair hw haw (μ:=μ) (ν:=ν) m hD.continuous hp hJ hT hpB hJB hTB hWeak hY hYt
  simp_rw [←hPe,←hKe,←hTe] at hPair
  have hSt:=normalized_fullTensor_stokes hT' hTt hY hYt
  simp_rw [←hDe] at hSt
  have hS:(∫x:S,⟪Y x,D' x⟫_ℝ∂ρ)+(∫x:S,⟪covariantCoordinates (covariantDerivative Y x),covariantCoordinates (T' x)⟫_ℝ∂ρ)=0:=by
    have h1:(∫x:S,⟪Y x,D' x⟫_ℝ∂ρ)=∫x:S,⟪D' x,Y x⟫_ℝ∂ρ:=integral_congr_ae (ae_of_all _ fun x=>real_inner_comm _ _)
    have h2:(∫x:S,⟪covariantCoordinates (covariantDerivative Y x),covariantCoordinates (T' x)⟫_ℝ∂ρ)=
      ∫x:S,⟪covariantCoordinates (T' x),covariantCoordinates (covariantDerivative Y x)⟫_ℝ∂ρ:=
      integral_congr_ae (ae_of_all _ fun x=>real_inner_comm _ _)
    rw [h1,h2,add_comm]
    exact hSt
  letI:CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI:=sphereProbability_openPos n
  have hCont:Continuous (fun x:S=>Y x):=hY.continuous.comp continuous_subtypeVal
  have hpI:Integrable (fun x:S=>⟪Y x,P x⟫_ℝ) ρ:=(hCont.inner (hP.continuous.comp continuous_subtypeVal)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hkI:Integrable (fun x:S=>⟪Y x,K x⟫_ℝ) ρ:=(hCont.inner (hK.continuous.comp continuous_subtypeVal)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdI:Integrable (fun x:S=>⟪Y x,D' x⟫_ℝ) ρ:=(hCont.inner (hD'.continuous.comp continuous_subtypeVal)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hE:(∫x:S,‖Y x‖^2∂ρ)=0:=by
    calc
      _=∫x:S,(n:ℝ)*⟪Y x,P x⟫_ℝ-⟪Y x,K x⟫_ℝ-⟪Y x,D' x⟫_ℝ∂ρ:=by
        apply integral_congr_ae
        apply ae_of_all
        intro x
        change ‖Y x‖^2=(n:ℝ)*⟪Y x,P x⟫_ℝ-⟪Y x,K x⟫_ℝ-⟪Y x,D' x⟫_ℝ
        rw [←real_inner_self_eq_norm_sq]
        conv_lhs=>rhs; unfold Y
        rw [inner_sub_right,inner_sub_right,real_inner_smul_right]
      _=(n:ℝ)*(∫x:S,⟪Y x,P x⟫_ℝ∂ρ)-(∫x:S,⟪Y x,K x⟫_ℝ∂ρ)-(∫x:S,⟪Y x,D' x⟫_ℝ∂ρ):=by
        let F(x:S):ℝ:=(n:ℝ)*⟪Y x,P x⟫_ℝ
        let L(x:S):ℝ:=⟪Y x,K x⟫_ℝ
        let R(x:S):ℝ:=⟪Y x,D' x⟫_ℝ
        have hF:Integrable F ρ:=hpI.const_mul _
        change (∫x:S,(F-L) x-R x∂ρ)=_
        have hL:Integrable L ρ:=hkI
        have hR:Integrable R ρ:=hdI
        rw [integral_sub (hF.sub hL) hR]
        change (∫x:S,F x-L x∂ρ)-(∫x:S,R x∂ρ)=_
        rw [integral_sub hF hL]
        unfold F L R
        rw [integral_const_mul]
      _=0:=by linarith only [hPair,hS]
  have hC:Continuous (fun x:S=>‖Y x‖^2):=hCont.norm.pow 2
  have hI:Integrable (fun x:S=>‖Y x‖^2) ρ:=hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAe:∀ᵐ x:S∂ρ,‖Y x‖^2=0:=(integral_eq_zero_iff_of_nonneg (fun _=>sq_nonneg _) hI).mp hE
  have hEq:EqOn (fun x:S=>‖Y x‖^2) (fun _=>0) univ:=
    eqOn_open_of_ae_eq (ae_restrict_of_ae hAe) isOpen_univ hC.continuousOn continuousOn_const
  intro x
  have hz:Y x=0:=norm_eq_zero.mp (sq_eq_zero_iff.mp (hEq (mem_univ _)))
  change (n:ℝ) • P x-K x-D' x=0 at hz
  rw [hDe] at hz
  exact (sub_eq_zero.mp hz).symm

end YauGap.Rotation
