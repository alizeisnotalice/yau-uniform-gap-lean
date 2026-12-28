module
public import YauGap.Rotation.ExponentialScalarSurfacePair
public import YauGap.Rotation.ExponentialPoissonScalarEnergy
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

set_option maxHeartbeats 1000000 in
/-- Scalar compensation and the actual tangential trace pairing after
smooth rotation averaging. Both are written in genuine group-first
integrals for the sharp-density limit. -/
theorem poisson_group_scalar_smoothed {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {f:Bool→V→ℝ}(hf:∀s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q)
    (hE:∀s q,q∈closure (YauGap.Separation.region M c s)→∀ᶠ y in 𝓝 q,fderiv ℝ (f s) y y=0)
    {d:ℝ}(hL:∀s q,q∈YauGap.Separation.region M c s→Laplacian.laplacian (f s) q=d)
    {a₀ b Lb:V→ℝ}(hb:ContDiff ℝ ∞ b)(hLb:ContDiff ℝ ∞ Lb)(hΔ:YauGap.Green.IsLaplacian M b Lb)
    (hTrace:∀s,EqOn (f s) a₀ M)(hCharge:EqOn b (sphereTraceCharge M c f) M)
    {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {D:B→ℝ}(hD:ContDiff ℝ ∞ D)(hMass:∫U:G,D (stabilizerValue 0 U)∂μ=1)
    (hSymm:∀U:G,D (stabilizerValue 0 U⁻¹)=D (stabilizerValue 0 U)):
    let m:=sphericalSurfaceMeasure M
    let u:=poissonScalarField M c f
    let p:=poissonVectorField M c f
    let J:=physicalSurfaceGradient M b
    (∫U:G,D (stabilizerValue 0 U)*(∫x:S,⟪p x,rotateSphereVector U⁻¹ p x⟫_ℝ∂ρ)∂μ)+d*(∫x:S,u x∂ρ)=
      (∫U:G,D (stabilizerValue 0 U)*(∫x:S,b x*u (rotationEvaluation x U)∂m)∂μ) ∧
    (∫U:G,D (stabilizerValue 0 U)*(∫x:S,⟪J x,rotateSphereVector U⁻¹ p x⟫_ℝ∂m)∂μ)=
      -(∫U:G,D (stabilizerValue 0 U)*(∫x:S,Lb x*u (rotationEvaluation x U)∂m)∂μ):=by
  dsimp only
  let m:=sphericalSurfaceMeasure M
  let u:=poissonScalarField M c f
  let p:=poissonVectorField M c f
  let J:=physicalSurfaceGradient M b
  letI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
  obtain ⟨hp,_,C,hC,hCB⟩:=physical_poisson_chamber_bounds hM hc hf
  obtain ⟨hu,E,hE0,hUB⟩:=poissonScalar_measurable_bounded hM hc hf
  obtain ⟨hJ,C',hC',hJB⟩:=physicalSurfaceGradient_measurable_bounded hM hb
  have hpB(x:S):‖p x‖≤max C E:=(hCB x).1.trans (le_max_left _ _)
  have huB(x:S):‖u x‖≤max C E:=(hUB x).trans (le_max_right _ _)
  have hWeak(Y:V→V)(hY:ContDiff ℝ ∞ Y)(hYt:∀q,‖q‖=1→⟪q,Y q⟫_ℝ=0):
      (∫x:S,u x*sphereDivergence (radialTangentField Y) x∂ρ)+(∫x:S,⟪p x,Y x⟫_ℝ∂ρ)=0:=
    normalized_poisson_scalar_gradient hM hc hf hTrace hY hYt
  obtain ⟨U,hU,hUe,hP⟩:=smoothedScalarGradient_identity μ hD hu hp huB hpB (poissonVectorField_tangent f) hWeak
  have hUmean:(∫x:S,U x∂ρ)=∫x:S,u x∂ρ:=by
    have h:= (smoothVolume_scalar_pair_groupFirst μ hD.continuous hu (j:=fun _=>1) measurable_const
      (C:=max E 1) (fun x=>(hUB x).trans (le_max_left _ _)) (fun _=>by simpa using (le_max_right E (1:ℝ)))).2
    have he:(∫x:S,U x∂ρ)=∫x:S,(1:ℝ)*smoothVolumeReceiver μ D smoothScalarAction u x∂ρ:=
      integral_congr_ae (ae_of_all _ fun x=>by change U x=1*smoothVolumeReceiver μ D smoothScalarAction u x;rw [one_mul,hUe])
    rw [he,h]
    simp only [mul_one]
    rw [integral_mul_const,hMass,one_mul]
  have hScalar:=normalized_poisson_scalar_weak hM hc hf hE hL hb hCharge hU
  have hScalar':(∫x:S,⟪p x,smoothVolumeReceiver μ D smoothVectorAction p x⟫_ℝ∂ρ)+d*(∫x:S,u x∂ρ)=
      ∫x:S,b x*smoothVolumeReceiver μ D smoothScalarAction u x∂m:=by
    have hLe:(∫x:S,⟪p x,roundGradient U x⟫_ℝ∂ρ)=∫x:S,⟪p x,smoothVolumeReceiver μ D smoothVectorAction p x⟫_ℝ∂ρ:=
      integral_congr_ae (ae_of_all _ fun x=>by change ⟪p x,roundGradient U x⟫_ℝ=_;rw [hP])
    have hRe:(∫x:S,b x*U x∂m)=∫x:S,b x*smoothVolumeReceiver μ D smoothScalarAction u x∂m:=
      integral_congr_ae (ae_of_all _ fun x=>by change b x*U x=_;rw [hUe])
    change (∫x:S,⟪p x,roundGradient U x⟫_ℝ∂ρ)+d*(∫x:S,U x∂ρ)=∫x:S,b x*U x∂m at hScalar
    rwa [hLe,hUmean,hRe] at hScalar
  obtain ⟨F,_,hbB⟩:=continuous_sphere_bounded (hb.continuous.comp continuous_subtypeVal)
  obtain ⟨F',_,hLbB⟩:=continuous_sphere_bounded (hLb.continuous.comp continuous_subtypeVal)
  constructor
  · have hBpair:(∫x:S,b x*smoothVolumeReceiver μ D smoothScalarAction u x∂m)=
      ∫U:G,D (stabilizerValue 0 U)*(∫x:S,b x*u (rotationEvaluation x U)∂m)∂μ:=
      (smoothVolume_scalar_surface_pair μ m hD.continuous hSymm hu (hb.continuous.comp continuous_subtypeVal).measurable
        (C:=max E F) (fun x=>(hUB x).trans (le_max_left _ _)) (fun x=>(hbB x).trans (le_max_right _ _))).2
    rw [(smoothVolume_vector_pair_groupFirst μ hD.continuous hp hp hpB hpB).2,hBpair] at hScalar'
    exact hScalar'
  · have hJp:=normalized_surface_gradient_pair hM hb hU hLb hΔ
    change (∫x:S,⟪J x,roundGradient U x⟫_ℝ∂m)=-(∫x:S,Lb x*U x∂m) at hJp
    have hLe:(∫x:S,⟪J x,roundGradient U x⟫_ℝ∂m)=∫x:S,⟪J x,smoothVolumeReceiver μ D smoothVectorAction p x⟫_ℝ∂m:=
      integral_congr_ae (ae_of_all _ fun x=>by change ⟪J x,roundGradient U x⟫_ℝ=_;rw [hP])
    have hRe:(∫x:S,Lb x*U x∂m)=∫x:S,Lb x*smoothVolumeReceiver μ D smoothScalarAction u x∂m:=
      integral_congr_ae (ae_of_all _ fun x=>by change Lb x*U x=_;rw [hUe])
    have hLpair:(∫x:S,Lb x*smoothVolumeReceiver μ D smoothScalarAction u x∂m)=
      ∫U:G,D (stabilizerValue 0 U)*(∫x:S,Lb x*u (rotationEvaluation x U)∂m)∂μ:=
      (smoothVolume_scalar_surface_pair μ m hD.continuous hSymm hu (hLb.continuous.comp continuous_subtypeVal).measurable
        (C:=max E F') (fun x=>(hUB x).trans (le_max_left _ _)) (fun x=>(hLbB x).trans (le_max_right _ _))).2
    rw [hLe,hRe,←smoothSurface_vector_adjoint hw haw (μ:=μ) (ν:=ν) m hD.continuous hSymm hJ hp
      (C:=max C' C) (fun x=>(hJB x).trans (le_max_left _ _)) (fun x=>(hCB x).1.trans (le_max_right _ _)),
      (smoothSurface_vector_pair_groupFirst hw haw (μ:=μ) (ν:=ν) m hD.continuous hJ hp
        (A:=max C' C) (fun x=>(hJB x).trans (le_max_left _ _)) (fun x=>(hCB x).1.trans (le_max_right _ _))).2,
      hLpair] at hJp
    exact hJp

end YauGap.Rotation
