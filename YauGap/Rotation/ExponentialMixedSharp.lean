module
public import YauGap.Rotation.ExponentialMixedSmoothed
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

set_option maxHeartbeats 1600000 in
/-- Sharp Haar density limit of the entire mixed formula for the same
actual smooth compensated Poisson chamber potential. The angular
fiber integral includes the closed short ball's boundary points. -/
theorem poisson_angular_mixed_sharp {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {f:Bool→V→ℝ}(hf:∀s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q)
    (hE:∀s q,q∈closure (YauGap.Separation.region M c s)→∀ᶠ y in 𝓝 q,fderiv ℝ (f s) y y=0)
    {d:ℝ}(hL:∀s q,q∈YauGap.Separation.region M c s→Laplacian.laplacian (f s) q=d)
    {a₀ b:V→ℝ}(ha₀:ContDiff ℝ ∞ a₀)(hb:ContDiff ℝ ∞ b)
    (hTrace:∀s,EqOn (f s) a₀ M)(hCharge:EqOn b (sphereTraceCharge M c f) M)
    {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {t:ℝ}(Q:SharpShortHaarApprox μ t):
    let m:=sphericalSurfaceMeasure M
    let p:=poissonVectorField M c f
    let T:=poissonTensorField M c f
    let N:=physicalSurfaceNormal M c
    let J:=physicalSurfaceGradient M b
    let I:=shortHaarProbability μ t
    (∫z:AngularPairDomain a,sharpShortHaarDensity μ t (gaugeRotation a w z.1.1 z.1.2 z.2)*
      angularPairCharge (a:=a) w (fun x:S=>b x) (fun x:S=>b x) N N z∂(m.prod m).prod ν)=
      2*(∫U:G,∫x:S,⟪J x,rotateSphereVector U⁻¹ p x⟫_ℝ∂m∂I)-
      (n:ℝ)*(∫U:G,∫x:S,⟪p x,rotateSphereVector U⁻¹ p x⟫_ℝ∂ρ∂I)-
      (∫U:G,∫x:S,⟪covariantCoordinates (T x),rotateSphereTensor U⁻¹ T x⟫_ℝ∂ρ∂I)+d^2:=by
  dsimp only
  let m:=sphericalSurfaceMeasure M
  let p:=poissonVectorField M c f
  let T:=poissonTensorField M c f
  let N:=physicalSurfaceNormal M c
  let J:=physicalSurfaceGradient M b
  let A:=physicalSurfaceTensor M c b
  let I:=shortHaarProbability μ t
  letI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
  obtain ⟨hp,hT,C,hC,hCB⟩:=physical_poisson_chamber_bounds hM hc hf
  obtain ⟨hJ,C',hC',hJB⟩:=physicalSurfaceGradient_measurable_bounded hM hb
  obtain ⟨hN,hNu⟩:=physicalSurfaceNormal_measurable_unit hM hc
  obtain ⟨E,hE0,hEB⟩:=continuous_sphere_bounded (hb.continuous.comp continuous_subtypeVal)
  let L:=max C C'
  have hpB(x:S):‖p x‖≤L:=(hCB x).1.trans (le_max_left _ _)
  have hTB(x:S):‖T x‖≤L:=(hCB x).2.trans (le_max_left _ _)
  have hJB'(x:S):‖J x‖≤L:=(hJB x).trans (le_max_right _ _)
  have hTC(x:S):‖covariantCoordinates (T x)‖≤‖covariantCoordinatesCLM (n:=n)‖*L:=by
    exact ((covariantCoordinatesCLM (n:=n)).le_opNorm (T x)).trans
      (mul_le_mul_of_nonneg_left (hTB x) (norm_nonneg _))
  let Jcorr(U:G):ℝ:=∫x:S,⟪J x,rotateSphereVector U⁻¹ p x⟫_ℝ∂m
  let pcorr(U:G):ℝ:=∫x:S,⟪p x,rotateSphereVector U⁻¹ p x⟫_ℝ∂ρ
  let Tcorr(U:G):ℝ:=∫x:S,⟪covariantCoordinates (T x),rotateSphereTensor U⁻¹ T x⟫_ℝ∂ρ
  have hJi:Integrable Jcorr μ:=by
    have h:=(smoothSurface_vector_pair_groupFirst hw haw (μ:=μ) (ν:=ν) m (D:=fun _=>1)
      continuous_const hJ hp hJB' hpB).1
    simpa only [one_mul] using h
  have hpi:Integrable pcorr μ:=by
    have h:=(smoothVolume_vector_pair_groupFirst μ (D:=fun _=>1) continuous_const hp hp hpB hpB).1
    simpa only [one_mul] using h
  have hTi:Integrable Tcorr μ:=by
    have h:=(smoothVolume_tensor_pair_groupFirst μ (D:=fun _=>1) continuous_const hT hT hTB hTB hTC).1
    simpa only [one_mul] using h
  let α(i:ℕ):ℝ:=∫z:AngularPairDomain a,Q.groupDensity i (gaugeRotation a w z.1.1 z.1.2 z.2)*
    angularPairCharge (a:=a) w (fun x:S=>b x) (fun x:S=>b x) N N z∂(m.prod m).prod ν
  let β(i:ℕ):ℝ:=2*(∫U:G,Q.groupDensity i U*Jcorr U∂μ)-
    (n:ℝ)*(∫U:G,Q.groupDensity i U*pcorr U∂μ)-
    (∫U:G,Q.groupDensity i U*Tcorr U∂μ)+d^2
  have hα:=angularPairCharge_sharp_limit Q w m m ν
    (hb.continuous.comp continuous_subtypeVal).measurable (hb.continuous.comp continuous_subtypeVal).measurable hN hN hE0 hEB hEB hNu hNu
  have hβ:Tendsto β atTop (𝓝 (2*(∫U,Jcorr U∂I)-(n:ℝ)*(∫U,pcorr U∂I)-(∫U,Tcorr U∂I)+d^2)) :=
    (((Q.integral_shortHaar_limit Jcorr hJi).const_mul 2).sub ((Q.integral_shortHaar_limit pcorr hpi).const_mul (n:ℝ))).sub
      (Q.integral_shortHaar_limit Tcorr hTi) |>.add_const (d^2)
  have hEq(i:ℕ):α i=β i:=by
    let D:=Q.density i
    have hD:ContDiff ℝ ∞ D:=Q.density_smooth i
    have hMass:∫U:G,D (stabilizerValue 0 U)∂μ=1:=Q.density_mass i
    have hSymm:∀U:G,D (stabilizerValue 0 U⁻¹)=D (stabilizerValue 0 U):=Q.density_symm i
    have h:=poisson_angular_mixed_smoothed hM hc hf hE hL ha₀ hb hTrace hCharge hw haw
      (μ:=μ) (ν:=ν) hD hMass hSymm
    change α i=
      2*(∫x:S,⟪J x,smoothVolumeReceiver μ D smoothVectorAction p x⟫_ℝ∂m)-
      (n:ℝ)*(∫x:S,⟪p x,smoothVolumeReceiver μ D smoothVectorAction p x⟫_ℝ∂ρ)-
      (∫x:S,⟪covariantCoordinates (T x),covariantCoordinates (smoothVolumeReceiver μ D smoothTensorAction T x)⟫_ℝ∂ρ)+d^2 at h
    rw [←smoothSurface_vector_adjoint hw haw (μ:=μ) (ν:=ν) m hD.continuous hSymm hJ hp hJB' hpB,
      (smoothSurface_vector_pair_groupFirst hw haw (μ:=μ) (ν:=ν) m hD.continuous hJ hp hJB' hpB).2,
      (smoothVolume_vector_pair_groupFirst μ hD.continuous hp hp hpB hpB).2,
      (smoothVolume_tensor_pair_groupFirst μ hD.continuous hT hT hTB hTB hTC).2] at h
    exact h
  have heq:α=β:=funext hEq
  change Tendsto α atTop _ at hα
  rw [heq] at hα
  exact tendsto_nhds_unique hα hβ

end YauGap.Rotation
