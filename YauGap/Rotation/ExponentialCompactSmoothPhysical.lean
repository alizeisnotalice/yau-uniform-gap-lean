module
public import YauGap.Rotation.ExponentialCompactSmoothFinal
public import YauGap.Rotation.IncrementTensorEnergyContinuous
public import YauGap.Limit.ActualPoissonSmoothChargeNormalize

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "H" => CovariantTensor n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V
local notation "W" => Measure.real (roundVolume n) univ
set_option maxHeartbeats 1800000

theorem incrementTensorEnergy_of_actual_profile {M:Set V}{c:Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:Separation.GlobalSides (Separation.wall M) c)
    {d:ℝ}(F:ActualSmoothPoissonCharge M c d)(I:Measure G)[IsProbabilityMeasure I]:
    incrementTensorEnergy I (F.TNormalized hM hc)=
      ∫U:G,∫x:S,‖covariantCoordinates (poissonTensorField M c F.f x)-
        rotateSphereTensor U (poissonTensorField M c F.f) x‖^2∂ρ∂I:=by
  rw [incrementTensorEnergy_actual]
  apply integral_congr_ae (ae_of_all _ fun U=>?_)
  apply integral_congr_ae
  have hAE:=F.TNormalized_ae hM hc
  have hInv:∀ᵐ x:S∂ρ,F.TNormalized hM hc (rotationEvaluation x U⁻¹)=
      covariantCoordinates (poissonTensorField M c F.f (rotationEvaluation x U⁻¹)):=
    (measurePreserving_rotationProbability U⁻¹).quasiMeasurePreserving.ae_eq_comp hAE
  filter_upwards [hAE,hInv] with x hx hy
  change ‖F.TNormalized hM hc x-incrementTensorAction U
      (F.TNormalized hM hc (rotationEvaluation x U⁻¹))‖^2=_
  rw [hx,hy,incrementTensorAction_coords]
  rfl

theorem poisson_angular_compact_profile_physical {M:Set V}{c:Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:Separation.GlobalSides (Separation.wall M) c)(hn:2≤n)
    {d:ℝ}(F:ActualSmoothPoissonCharge M c d)
    {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {t C:ℝ}(B:ActualCompactAngularKernel μ ν w t C)(ht:0<t)(htsmall:t≤1/2)(hC:0≤C)
    [IsProbabilityMeasure (shortHaarProbability μ t)]:
    let m:=sphericalSurfaceMeasure M
    let wgt:=sphericalRadialAreaRatio V n
    let k:=shortHaarKernel μ ν w t
    let L:=surfaceKernelTraceGradient M c wgt t k F.b
    let U:=wedgeActualPotential M wgt t k F.b
    let I:=shortHaarProbability μ t
    ∃ ε:ℝ,|ε|≤(n:ℝ)*C*t^2*(W⁻¹)^2*(∫x,|F.b x|∂surfaceMeasure M)^2∧
      angularScaleSharpIntegral μ ν w t m (fun x:S=>F.b x) (physicalSurfaceNormal M c)=
        (1/2:ℝ)*incrementTensorEnergy I (F.TNormalized hM hc)-
        2*(W⁻¹)^2*(∫y,⟪surfaceGradient M F.b y,L y⟫_ℝ∂surfaceMeasure M)+
        (n:ℝ)*(W⁻¹)^2*(∫y,F.b y*U y∂surfaceMeasure M)+ε:=by
  dsimp only
  let m:=sphericalSurfaceMeasure M
  let wgt:=sphericalRadialAreaRatio V n
  let k:=shortHaarKernel μ ν w t
  let L:=surfaceKernelTraceGradient M c wgt t k F.b
  let U:=wedgeActualPotential M wgt t k F.b
  let I:=shortHaarProbability μ t
  obtain ⟨ε,hε,hEq⟩:=poisson_angular_compact_smooth_gradient hM hc hn F.hf F.radial F.laplace F.ha F.hb
    F.trace F.charge hw haw B ht htsmall hC
  have hU:ContinuousOn U (unitSphere n):=wedgeActualPotential_continuousOn_sphere hM hn
    (sphericalRadialAreaRatio_pos n) ht B.t_pi hC B.radial_integrable B.size (F.hb.of_le (by simp))
  have hUm:AEStronglyMeasurable U (surfaceMeasure M):=by
    have hMS:M⊆unitSphere n:=hM.2.2.1
    simpa only [surfaceMeasure,Measure.restrict_restrict_of_subset (Subset.rfl:M⊆M)] using
      ((hU.mono hMS).aemeasurable (μ:=surfaceMeasure M) hM.1.measurableSet).aestronglyMeasurable
  have hEm:AEStronglyMeasurable (fun y:V=>F.b y*(-(W⁻¹*U y))) (surfaceMeasure M):=
    F.hb.continuous.aestronglyMeasurable.mul (hUm.const_mul W⁻¹).neg
  have hEeq:(∫x:S,F.b x*(-(W⁻¹*U x))∂m)= -(W⁻¹)^2*(∫y,F.b y*U y∂surfaceMeasure M):=by
    rw [integral_sphericalSurfaceMeasure_ae hM _ hEm]
    have he:(fun y:V=>F.b y*(-(W⁻¹*U y)))=fun y=>-W⁻¹*(F.b y*U y):=by funext y;ring
    rw [he,integral_const_mul]
    ring
  have hMass:(∫x:S,|F.b x|∂m)=W⁻¹*(∫x,|F.b x|∂surfaceMeasure M):=
    integral_sphericalSurfaceMeasure_ae hM _ F.hb.continuous.abs.aestronglyMeasurable
  change |ε|≤(n:ℝ)*C*t^2*(∫x:S,|F.b x|∂m)^2 at hε
  rw [hMass,mul_pow] at hε
  refine ⟨ε,by convert hε using 1 <;> ring,?_⟩
  change angularScaleSharpIntegral μ ν w t m (fun x:S=>F.b x) (physicalSurfaceNormal M c)=
    (1/2:ℝ)*(∫Z:G,∫x:S,‖covariantCoordinates (poissonTensorField M c F.f x)-
      rotateSphereTensor Z⁻¹ (poissonTensorField M c F.f) x‖^2∂ρ∂I)-
      2*(W⁻¹)^2*(∫y,⟪surfaceGradient M F.b y,L y⟫_ℝ∂surfaceMeasure M)-
      (n:ℝ)*(∫x:S,F.b x*(-(W⁻¹*U x))∂m)+ε at hEq
  -- The smooth identity uses inverse rotations; the actual short law
  -- is invariant under inversion including its boundary.
  let E(Z:G):ℝ:=∫x:S,‖covariantCoordinates (poissonTensorField M c F.f x)-
      rotateSphereTensor Z (poissonTensorField M c F.f) x‖^2∂ρ
  obtain ⟨hp,hT,C0,hC0,hCB⟩:=physical_poisson_chamber_bounds hM hc F.hf
  have hEjoint:Measurable (fun p:G×S=>‖covariantCoordinates (poissonTensorField M c F.f p.2)-
      rotateSphereTensor p.1 (poissonTensorField M c F.f) p.2‖^2):=
    ((covariantCoordinates_continuous.measurable.comp (hT.comp measurable_snd)).sub
      (rotateSphereTensor_measurable hT)).norm.pow_const 2
  have hEC:Measurable E:=hEjoint.stronglyMeasurable.integral_prod_right'.measurable
  have hEE:(∫Z:G,E Z⁻¹∂I)=∫Z:G,E Z∂I:=by
    have he:=integral_map (μ:=I) B.inv.measurable.aemeasurable hEC.aestronglyMeasurable
    rw [B.inv.map_eq] at he
    exact he.symm
  change _=(1/2:ℝ)*(∫Z:G,E Z⁻¹∂I)-2*(W⁻¹)^2*(∫y,⟪surfaceGradient M F.b y,L y⟫_ℝ∂surfaceMeasure M)-
      (n:ℝ)*(∫x:S,F.b x*(-(W⁻¹*U x))∂m)+ε at hEq
  rw [hEE,hEeq,←incrementTensorEnergy_of_actual_profile hM hc F I] at hEq
  exact hEq.trans (by ring)

end YauGap.Rotation
