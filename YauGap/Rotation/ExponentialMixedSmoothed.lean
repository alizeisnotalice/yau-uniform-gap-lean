module
public import YauGap.Rotation.ExponentialMixedSurfacePair
public import YauGap.Rotation.ExponentialSurfaceVectorAdjoint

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

set_option maxHeartbeats 1600000 in
/-- Actual smooth rotation density form of the angular mixed identity, on a
piecewise-smooth compensated Poisson potential with true common value
and normal charge. No angular statistic is postulated. -/
theorem poisson_angular_mixed_smoothed {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {f:Bool→V→ℝ}(hf:∀s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q)
    (hE:∀s q,q∈closure (YauGap.Separation.region M c s)→∀ᶠ y in 𝓝 q,fderiv ℝ (f s) y y=0)
    {d:ℝ}(hL:∀s q,q∈YauGap.Separation.region M c s→Laplacian.laplacian (f s) q=d)
    {a₀ b:V→ℝ}(ha₀:ContDiff ℝ ∞ a₀)(hb:ContDiff ℝ ∞ b)
    (hTrace:∀s,EqOn (f s) a₀ M)(hCharge:EqOn b (sphereTraceCharge M c f) M)
    {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {D:B→ℝ}(hD:ContDiff ℝ ∞ D)(hDensity:∫U:G,D (stabilizerValue 0 U)∂μ=1)
    (hSymm:∀U:G,D (stabilizerValue 0 U⁻¹)=D (stabilizerValue 0 U)):
    let m:=sphericalSurfaceMeasure M
    let p:=poissonVectorField M c f
    let T:=poissonTensorField M c f
    let N:=physicalSurfaceNormal M c
    let J:=physicalSurfaceGradient M b
    (∫z:AngularPairDomain a,D (stabilizerValue 0 (gaugeRotation a w z.1.1 z.1.2 z.2))*
      angularPairCharge (a:=a) w (fun x:S=>b x) (fun x:S=>b x) N N z∂(m.prod m).prod ν)=
      2*(∫x:S,⟪J x,smoothVolumeReceiver μ D smoothVectorAction p x⟫_ℝ∂m)-
      (n:ℝ)*(∫x:S,⟪p x,smoothVolumeReceiver μ D smoothVectorAction p x⟫_ℝ∂ρ)-
      (∫x:S,⟪covariantCoordinates (T x),covariantCoordinates (smoothVolumeReceiver μ D smoothTensorAction T x)⟫_ℝ∂ρ)+d^2:=by
  dsimp only
  let m:=sphericalSurfaceMeasure M
  let p:=poissonVectorField M c f
  let T:=poissonTensorField M c f
  let N:=physicalSurfaceNormal M c
  let J:=physicalSurfaceGradient M b
  let A:=physicalSurfaceTensor M c b
  letI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
  obtain ⟨hp,hT,C,hC,hCB⟩:=physical_poisson_chamber_bounds hM hc hf
  obtain ⟨hA,C',hC',hAB⟩:=physicalSurfaceTensor_measurable_bounded hM hc hb.continuous
  obtain ⟨hJ,C'',hC'',hJB⟩:=physicalSurfaceGradient_measurable_bounded hM hb
  let L:=max C (max C' C'')
  have hpB(x:S):‖p x‖≤L:=(hCB x).1.trans (le_max_left _ _)
  have hTB(x:S):‖T x‖≤L:=(hCB x).2.trans (le_max_left _ _)
  have hAB'(x:S):‖A x‖≤L:=(hAB x).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hJB'(x:S):‖J x‖≤L:=(hJB x).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hpTan(x:S):⟪(x:V),p x⟫_ℝ=0:=poissonVectorField_tangent f x
  have hTRad(x:S):T x (x:V)=0:=poissonTensorField_radial_zero f x
  have hTTan(x:S)(u:V):⟪(x:V),T x u⟫_ℝ=0:=(real_inner_comm _ _).trans (poissonTensorField_range_tangent f x u)
  obtain ⟨hARad,hATan⟩:=physicalSurfaceTensor_tangent_ae hM hc b
  have hWeak(H:V→B)(hH:ContDiff ℝ ∞ H)(hHT:∀q,‖q‖=1→∀u,⟪q,H q u⟫_ℝ=0):
      (∫y:S,⟪covariantCoordinates (A y),covariantCoordinates (H y)⟫_ℝ∂m)=
        (∫y:S,⟪covariantCoordinates (T y),covariantCoordinates (H y)⟫_ℝ∂ρ)+
        ∫y:S,⟪p y,poissonFullTensorDiv H y⟫_ℝ∂ρ:=
    normalized_poisson_weak_tensor hM hc hf hTrace hCharge hb hH hHT
  obtain ⟨P,R,A',hP,hR,hA',hPe,hRe,hAe,hId⟩:=smoothedHessian_identity hw haw (μ:=μ) (ν:=ν) m hD
    hp hT hA hpB hTB hAB' hpTan hTRad hTTan hARad hATan hWeak
  obtain ⟨K,hK,hKe⟩:=smoothSurfaceVector_ext_global hw haw ν m hD hJ hJB'
  have hPt(q:V)(hq:‖q‖=1):⟪q,P q⟫_ℝ=0:=by
    let x:S:=⟨q,mem_sphere_zero_iff_norm.mpr hq⟩
    change ⟪(x:V),P x⟫_ℝ=0
    rw [hPe]
    exact smoothVolumeVector_tangent μ hD.continuous hp hpB hpTan x
  have hKt(q:V)(hq:‖q‖=1):⟪q,K q⟫_ℝ=0:=by
    let x:S:=⟨q,mem_sphere_zero_iff_norm.mpr hq⟩
    change ⟪(x:V),K x⟫_ℝ=0
    rw [hKe]
    exact smoothSurfaceVector_tangent hw haw ν m hD.continuous hJ hJB'
      (ae_of_all _ (physicalSurfaceGradient_tangent hM hb)) x
  have hRt(q:V)(hq:‖q‖=1)(u:V):⟪q,R q u⟫_ℝ=0:=by
    let x:S:=⟨q,mem_sphere_zero_iff_norm.mpr hq⟩
    change ⟪(x:V),R x u⟫_ℝ=0
    rw [hRe]
    exact (smoothVolumeTensor_tangent μ hD.continuous hT hTB hTRad hTTan x).2 u
  have hRrad(x:S):R x (x:V)=0:=by
    rw [hRe]
    exact (smoothVolumeTensor_tangent μ hD.continuous hT hTB hTRad hTTan x).1
  have hRtr(x:S):traceCLM n (R x)=d:=by
    rw [hRe]
    exact smoothVolumeTensor_trace_const μ hD.continuous hDensity hT hTB (poissonTensorField_trace hM hc hf hE hL) x
  have hDivWeak(Y:V→V)(hY:ContDiff ℝ ∞ Y)(hYt:∀q,‖q‖=1→⟪q,Y q⟫_ℝ=0):
      (∫y:S,⟪covariantCoordinates (T y),covariantCoordinates (covariantDerivative Y y)⟫_ℝ∂ρ)+
      (n:ℝ)*(∫y:S,⟪p y,Y y⟫_ℝ∂ρ)=∫y:S,⟪J y,Y y⟫_ℝ∂m:=
    normalized_poisson_weak_divergence hM hc hf hE hL ha₀ hb hTrace hCharge hY hYt
  have hDiv:=smoothedDivergence_identity hw haw (μ:=μ) (ν:=ν) m hD hp hJ hT hpB hJB' hTB hDivWeak
    hP hK hR hPe hKe hRe hPt hKt hRt
  have hA_R:=hWeak R hR hRt
  simp_rw [hDiv,inner_sub_right,real_inner_smul_right] at hA_R
  have hM0:=poissonCharge_mass hM hc hf hE hL hTrace hCharge hb
  have hSurface:=mixed_surface_pair hM hc hb hM0 hP hR hA' hPt hRrad hRtr hId
  change (∫x:S,⟪covariantCoordinates (chargeTraceComplement (fun y:S=>b y) N x),covariantCoordinates (A' x)⟫_ℝ∂m)=
    d^2-(∫x:S,⟪covariantCoordinates (A x),covariantCoordinates (R x)⟫_ℝ∂m)+∫x:S,⟪J x,P x⟫_ℝ∂m at hSurface
  have hAdj:=smoothSurface_vector_adjoint hw haw (μ:=μ) (ν:=ν) m hD.continuous hSymm hJ hp hJB' hpB
  simp_rw [←hKe,←hPe] at hAdj
  have hI₁:Integrable (fun x:S=>⟪p x,P x⟫_ℝ) ρ:=by
    obtain ⟨E,_,hB⟩:=continuous_sphere_bounded (hP.continuous.comp continuous_subtypeVal)
    let F(x:S):V×V:=(p x,P x)
    have hm:Measurable F:=hp.prodMk (hP.continuous.comp continuous_subtypeVal).measurable
    have hB'(x:S):‖F x‖≤max L E:=max_le ((hpB _).trans (le_max_left _ _)) ((hB _).trans (le_max_right _ _))
    exact integrable_continuous_comp_bounded (m:=ρ) hm hB' (show Continuous (fun q:V×V=>⟪q.1,q.2⟫_ℝ) from continuous_fst.inner continuous_snd)
  have hI₂:Integrable (fun x:S=>⟪p x,K x⟫_ℝ) ρ:=by
    obtain ⟨E,_,hB⟩:=continuous_sphere_bounded (hK.continuous.comp continuous_subtypeVal)
    let F(x:S):V×V:=(p x,K x)
    have hm:Measurable F:=hp.prodMk (hK.continuous.comp continuous_subtypeVal).measurable
    have hB'(x:S):‖F x‖≤max L E:=max_le ((hpB _).trans (le_max_left _ _)) ((hB _).trans (le_max_right _ _))
    exact integrable_continuous_comp_bounded (m:=ρ) hm hB' (show Continuous (fun q:V×V=>⟪q.1,q.2⟫_ℝ) from continuous_fst.inner continuous_snd)
  rw [integral_sub (hI₁.const_mul (n:ℝ)) hI₂,integral_const_mul,hAdj] at hA_R
  have hFinal:(∫x:S,⟪covariantCoordinates (chargeTraceComplement (fun y:S=>b y) N x),covariantCoordinates (A' x)⟫_ℝ∂m)=
      2*(∫x:S,⟪J x,P x⟫_ℝ∂m)-(n:ℝ)*(∫x:S,⟪p x,P x⟫_ℝ∂ρ)-
      (∫x:S,⟪covariantCoordinates (T x),covariantCoordinates (R x)⟫_ℝ∂ρ)+d^2:=by
    linarith only [hA_R,hSurface]
  obtain ⟨hNm,hNu⟩:=physicalSurfaceNormal_measurable_unit hM hc
  obtain ⟨E,hE0,hEB⟩:=continuous_sphere_bounded (hb.continuous.comp continuous_subtypeVal)
  have hAng:=angularPairCharge_smoothed hw haw m m ν hD.continuous
    (hb.continuous.comp continuous_subtypeVal).measurable (hb.continuous.comp continuous_subtypeVal).measurable
    hNm hNm hE0 hEB hEB hNu hNu (physicalSurfaceNormal_tangent_ae hM hc)
  change (∫x:S,⟪covariantCoordinates (chargeTraceComplement (fun y:S=>b y) N x),
    covariantCoordinates (smoothSurfaceReceiver ν w m D smoothTensorAction A x)⟫_ℝ∂m)=_ at hAng
  have hAngL:(∫x:S,⟪covariantCoordinates (chargeTraceComplement (fun y:S=>b y) N x),covariantCoordinates (A' x)⟫_ℝ∂m)=
      ∫x:S,⟪covariantCoordinates (chargeTraceComplement (fun y:S=>b y) N x),
        covariantCoordinates (smoothSurfaceReceiver ν w m D smoothTensorAction A x)⟫_ℝ∂m:=by
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      change ⟪covariantCoordinates (chargeTraceComplement (fun y:S=>b y) N x),covariantCoordinates (A' x)⟫_ℝ=_
      rw [hAe]
  have hAng':=hAngL.trans hAng
  change (∫z:AngularPairDomain a,D (stabilizerValue 0 (gaugeRotation a w z.1.1 z.1.2 z.2))*
    angularPairCharge (a:=a) w (fun x:S=>b x) (fun x:S=>b x) N N z∂(m.prod m).prod ν)=_
  calc
    _=∫x:S,⟪covariantCoordinates (chargeTraceComplement (fun y:S=>b y) N x),covariantCoordinates (A' x)⟫_ℝ∂m:=hAng'.symm
    _=2*(∫x:S,⟪J x,P x⟫_ℝ∂m)-(n:ℝ)*(∫x:S,⟪p x,P x⟫_ℝ∂ρ)-
      (∫x:S,⟪covariantCoordinates (T x),covariantCoordinates (R x)⟫_ℝ∂ρ)+d^2:=hFinal
    _=_:=by simp_rw [hPe,hRe]; rfl

end YauGap.Rotation
