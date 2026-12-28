module
public import YauGap.Rotation.ExponentialNormalizedStokes
public import YauGap.Rotation.ExponentialReceiverTangency
public import YauGap.Rotation.ExponentialGroupFirstVolume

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

/-- Smoothed form of the actual weak tensor jump. The input weak identity
is precisely normalized_poisson_weak_tensor, not a postulated smoothing
identity. -/
theorem smoothedHessian_pair {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    (m:Measure S)[IsFiniteMeasure m]{D:B→ℝ}(hD:Continuous D)
    {p:S→V}{T A:S→B}(hp:Measurable p)(hT:Measurable T)(hA:Measurable A)
    {C:ℝ}(hpB:∀x,‖p x‖≤C)(hTB:∀x,‖T x‖≤C)(hAB:∀x,‖A x‖≤C)
    (hWeak:∀H:V→B,ContDiff ℝ ∞ H→(∀q,‖q‖=1→∀u,⟪q,H q u⟫_ℝ=0)→
      (∫ y:S,⟪covariantCoordinates (A y),covariantCoordinates (H y)⟫_ℝ∂m)=
        (∫ y:S,⟪covariantCoordinates (T y),covariantCoordinates (H y)⟫_ℝ∂ρ)+
        ∫ y:S,⟪p y,poissonFullTensorDiv H y⟫_ℝ∂ρ)
    {H:V→B}(hH:ContDiff ℝ ∞ H)(hHT:∀q,‖q‖=1→∀u,⟪q,H q u⟫_ℝ=0):
    (∫ x:S,⟪covariantCoordinates (H x),covariantCoordinates (smoothSurfaceReceiver ν w m D smoothTensorAction A x)⟫_ℝ∂ρ)=
      (∫ x:S,⟪covariantCoordinates (H x),covariantCoordinates (smoothVolumeReceiver μ D smoothTensorAction T x)⟫_ℝ∂ρ)+
      ∫ x:S,⟪poissonFullTensorDiv H x,smoothVolumeReceiver μ D smoothVectorAction p x⟫_ℝ∂ρ:=by
  let g(x:S):B:=H x
  let j(x:S):V:=poissonFullTensorDiv H x
  have hg:Continuous g:=hH.continuous.comp continuous_subtypeVal
  have hj:Continuous j:=continuousOn_univ.mp ((poissonFullTensorDiv_continuousOn_sphere hH).comp
    continuous_subtypeVal.continuousOn (fun x _=>x.property))
  obtain ⟨K,_,hgB⟩:=continuous_sphere_bounded hg
  obtain ⟨L,_,hgC⟩:=continuous_sphere_bounded (covariantCoordinates_continuous.comp hg)
  obtain ⟨J,_,hjB⟩:=continuous_sphere_bounded hj
  have h1:=smoothSurface_tensor_pair_groupFirst hw haw (μ:=μ) (ν:=ν) m hD hA hg.measurable
    (A:=max C K) (fun x=>(hAB x).trans (le_max_left _ _)) (fun x=>(hgB x).trans (le_max_right _ _)) hgC
  have h2:=smoothVolume_tensor_pair_groupFirst μ hD hT hg.measurable
    (A:=max C K) (fun x=>(hTB x).trans (le_max_left _ _)) (fun x=>(hgB x).trans (le_max_right _ _)) hgC
  have h3:=smoothVolume_vector_pair_groupFirst μ hD hp hj.measurable
    (A:=max C J) (fun x=>(hpB x).trans (le_max_left _ _)) (fun x=>(hjB x).trans (le_max_right _ _))
  change (∫ x:S,⟪covariantCoordinates (g x),covariantCoordinates (smoothSurfaceReceiver ν w m D smoothTensorAction A x)⟫_ℝ∂ρ)=
    (∫ x:S,⟪covariantCoordinates (g x),covariantCoordinates (smoothVolumeReceiver μ D smoothTensorAction T x)⟫_ℝ∂ρ)+
      ∫ x:S,⟪j x,smoothVolumeReceiver μ D smoothVectorAction p x⟫_ℝ∂ρ
  rw [h1.2,h2.2,h3.2,←integral_add h2.1 h3.1]
  apply integral_congr_ae
  apply ae_of_all
  intro U
  let e:=Unitary.linearIsometryEquiv U.1
  have hW:=hWeak (rotateTensor e.symm H) (poissonTensor_rotate_smooth e.symm hH)
    (rotateTensor_sphere_tangent e.symm hHT)
  have hAeq(y:S):rotateSphereTensor U⁻¹ g y=covariantCoordinates (rotateTensor e.symm H y):=
    rotateSphereTensor_inv_restrict U H y
  have hPeq(y:S):rotateSphereVector U⁻¹ j y=poissonFullTensorDiv (rotateTensor e.symm H) y:=
    rotateSphereVector_inv_div U hH y
  simp_rw [hAeq,hPeq]
  rw [hW,mul_add]

/-- A genuine smooth identity after averaging the actual weak Hessian
jump with any smooth group density. The norm-test uses a true globally
smooth extension of the covariant derivative. -/
theorem smoothedHessian_identity {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsHaarMeasure ν][IsProbabilityMeasure ν]
    (m:Measure S)[IsFiniteMeasure m]{D:B→ℝ}(hD:ContDiff ℝ ∞ D)
    {p:S→V}{T A:S→B}(hp:Measurable p)(hT:Measurable T)(hA:Measurable A)
    {C:ℝ}(hpB:∀x,‖p x‖≤C)(hTB:∀x,‖T x‖≤C)(hAB:∀x,‖A x‖≤C)
    (hpTan:∀x:S,⟪(x:V),p x⟫_ℝ=0)
    (hTRad:∀x:S,T x (x:V)=0)(hTTan:∀x:S,∀u,⟪(x:V),T x u⟫_ℝ=0)
    (hARad:∀ᵐ (x:S)∂m,A x (x:V)=0)(hATan:∀ᵐ (x:S)∂m,∀u,⟪(x:V),A x u⟫_ℝ=0)
    (hWeak:∀H:V→B,ContDiff ℝ ∞ H→(∀q,‖q‖=1→∀u,⟪q,H q u⟫_ℝ=0)→
      (∫ y:S,⟪covariantCoordinates (A y),covariantCoordinates (H y)⟫_ℝ∂m)=
        (∫ y:S,⟪covariantCoordinates (T y),covariantCoordinates (H y)⟫_ℝ∂ρ)+
        ∫ y:S,⟪p y,poissonFullTensorDiv H y⟫_ℝ∂ρ):
    ∃ P:V→V,∃ T' A':V→B,ContDiff ℝ ∞ P∧ContDiff ℝ ∞ T'∧ContDiff ℝ ∞ A'∧
      (∀ x:S,P x=smoothVolumeReceiver μ D smoothVectorAction p x)∧
      (∀ x:S,T' x=smoothVolumeReceiver μ D smoothTensorAction T x)∧
      (∀ x:S,A' x=smoothSurfaceReceiver ν w m D smoothTensorAction A x)∧
      (∀ x:S,A' x=T' x-covariantDerivative P x):=by
  obtain ⟨P,hP,hPe⟩:=smoothVolumeVector_ext_global μ hD hp hpB
  obtain ⟨T',hT',hTe⟩:=smoothVolumeTensor_ext_global μ hD hT hTB
  obtain ⟨A',hA',hAe⟩:=smoothSurfaceTensor_ext_global hw haw ν m hD hA hAB
  obtain ⟨Q,hQ,hQe⟩:=covariantDerivative_smooth_extension hP
  have hPt(q:V)(hq:‖q‖=1):⟪q,P q⟫_ℝ=0:=by
    let x:S:=⟨q,mem_sphere_zero_iff_norm.mpr hq⟩
    exact (show ⟪(x:V),P x⟫_ℝ=0 from by rw [hPe];exact smoothVolumeVector_tangent μ hD.continuous hp hpB hpTan x)
  have hTt(q:V)(hq:‖q‖=1)(u:V):⟪q,T' q u⟫_ℝ=0:=by
    let x:S:=⟨q,mem_sphere_zero_iff_norm.mpr hq⟩
    exact (show ⟪(x:V),T' x u⟫_ℝ=0 from by rw [hTe];exact (smoothVolumeTensor_tangent μ hD.continuous hT hTB hTRad hTTan x).2 u)
  have hAt(q:V)(hq:‖q‖=1)(u:V):⟪q,A' q u⟫_ℝ=0:=by
    let x:S:=⟨q,mem_sphere_zero_iff_norm.mpr hq⟩
    exact (show ⟪(x:V),A' x u⟫_ℝ=0 from by rw [hAe];exact (smoothSurfaceTensor_tangent hw haw ν m hD.continuous hA hAB hARad hATan x).2 u)
  let R(q:V):B:=A' q-T' q+Q q
  have hR:ContDiff ℝ ∞ R:=(hA'.sub hT').add hQ
  have hRt(q:V)(hq:‖q‖=1)(u:V):⟪q,R q u⟫_ℝ=0:=by
    let x:S:=⟨q,mem_sphere_zero_iff_norm.mpr hq⟩
    have hQq:Q q=covariantDerivative P q:=hQe x
    change ⟪q,A' q u-T' q u+Q q u⟫_ℝ=0
    rw [inner_add_right,inner_sub_right,hAt q hq,hTt q hq,hQq]
    have h:=inner_sphereTangentProjection_position hq (fderiv ℝ (radialTangentField P) q u)
    change ⟪covariantDerivative P q u,q⟫_ℝ=0 at h
    rw [show ⟪q,covariantDerivative P q u⟫_ℝ=0 from (real_inner_comm _ _).trans h]
    ring
  have hPair:=smoothedHessian_pair hw haw (μ:=μ) (ν:=ν) m hD.continuous hp hT hA hpB hTB hAB hWeak hR hRt
  simp_rw [←hAe,←hTe,←hPe] at hPair
  have hSt:=normalized_fullTensor_stokes hR hRt hP hPt
  simp_rw [←hQe] at hSt
  let F(x:S):ℝ:=⟪covariantCoordinates (R x),covariantCoordinates (A' x)⟫_ℝ
  let J(x:S):ℝ:=⟪covariantCoordinates (R x),covariantCoordinates (T' x)⟫_ℝ
  let L(x:S):ℝ:=⟪covariantCoordinates (R x),covariantCoordinates (Q x)⟫_ℝ
  have hM(s:V→B)(hs:Continuous s):Continuous (fun x:S=>covariantCoordinates (s x)):=
    covariantCoordinates_continuous.comp (hs.comp continuous_subtypeVal)
  letI:CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hFI:Integrable F ρ:=((hM R hR.continuous).inner (hM A' hA'.continuous)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hJI:Integrable J ρ:=((hM R hR.continuous).inner (hM T' hT'.continuous)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hLI:Integrable L ρ:=((hM R hR.continuous).inner (hM Q hQ.continuous)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hE:(∫ x:S,‖covariantCoordinates (R x)‖^2∂ρ)=0:=by
    calc
      _=∫x:S,(F x-J x)+L x∂ρ:=by
        apply integral_congr_ae
        apply ae_of_all
        intro x
        change ‖covariantCoordinates (R x)‖^2=F x-J x+L x
        rw [←real_inner_self_eq_norm_sq]
        change ⟪covariantCoordinates (R x),covariantCoordinatesCLM (A' x-T' x+Q x)⟫_ℝ=_
        rw [map_add,map_sub,inner_add_right,inner_sub_right]
        rfl
      _=(∫x,F x∂ρ)-(∫x,J x∂ρ)+(∫x,L x∂ρ):=by
        change (∫x:S,(F-J) x+L x∂ρ)=_
        rw [integral_add (hFI.sub hJI) hLI]
        change (∫x,F x-J x∂ρ)+(∫x,L x∂ρ)=_
        rw [integral_sub hFI hJI]
      _=0:=by
        change (∫x:S,⟪covariantCoordinates (R x),covariantCoordinates (A' x)⟫_ℝ∂ρ)-
          (∫x:S,⟪covariantCoordinates (R x),covariantCoordinates (T' x)⟫_ℝ∂ρ)+
          (∫x:S,⟪covariantCoordinates (R x),covariantCoordinates (Q x)⟫_ℝ∂ρ)=0
        linarith [hPair,hSt]
  have hZero:=continuous_tensor_zero_of_energy (T:=fun x:S=>R x) (hR.continuous.comp continuous_subtypeVal) hE
  refine ⟨P,T',A',hP,hT',hA',hPe,hTe,hAe,?_⟩
  intro x
  have h:=hZero x
  change A' x-T' x+Q x=0 at h
  rw [hQe] at h
  calc
    A' x=A' x-T' x+covariantDerivative P x+(T' x-covariantDerivative P x):=by abel
    _=T' x-covariantDerivative P x:=by rw [h,zero_add]

end YauGap.Rotation
