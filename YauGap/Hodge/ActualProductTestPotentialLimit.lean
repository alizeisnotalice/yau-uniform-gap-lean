module

public import YauGap.Hodge.ActualProductTestPotentialGradient
public import YauGap.Sampling.LocalGreenLocalValueSurfaceVolume
public import YauGap.Rotation.RootWedgeTruncatedSchur

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap Real
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The true regularization equals the original singular potential on an
open neighborhood of any fixed off-wall point for all sufficiently large
regularization indices. Hence also the true first derivatives agree. -/
theorem actualProduct_regularized_eventuallyEq {M:Set V}(hM:Hypersurface M)
    {weight t:ℝ}{k:ℝ→ℝ} (G:V→ℝ) {x:V}(hx:‖x‖=1)(hxM:x∉M):
    ∀ᶠ j:ℕ in atTop,surfaceRegularizedPotential M weight t k G j=ᶠ[𝓝 x]
      wedgeActualPotential M weight t k G:=by
  obtain ⟨p,hp,hmax⟩:=hM.1.exists_isMaxOn hM.2.1.nonempty (innerSL ℝ x).continuous.continuousOn
  have hp1:=wedge_inner_lt_one_of_off hx (hM.2.2.1 p hp) (fun h=>hxM (h ▸ hp))
  let ε:ℝ:=(1-⟪x,p⟫_ℝ)/2
  have hε:0<ε:=by dsimp[ε];linarith
  obtain ⟨N,hN⟩:=exists_nat_ge (2/ε)
  filter_upwards[eventually_ge_atTop N] with j hj
  filter_upwards[ball_mem_nhds x hε] with z hz
  unfold surfaceRegularizedPotential wedgeActualPotential
  apply integral_congr_ae
  filter_upwards[ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
  have hh:⟪x,y⟫_ℝ≤⟪x,p⟫_ℝ:=hmax hy
  have hI:=real_inner_le_norm y (z-x)
  rw[hM.2.2.1 y hy,one_mul,inner_sub_right,real_inner_comm z y,real_inner_comm x y] at hI
  have hz':‖z-x‖<ε:=by rwa[mem_ball,dist_eq_norm] at hz
  have hδ:ε≤1-⟪z,y⟫_ℝ:=by dsimp[ε] at hz'⊢;linarith
  have hJ:2/ε≤(j:ℝ)+1:=hN.trans (by exact_mod_cast Nat.le_succ_of_le hj)
  have hJ':2≤((j:ℝ)+1)*ε:=(div_le_iff₀ hε).mp hJ
  have hC:surfaceKernelCutoff j ⟪z,y⟫_ℝ=1:=by
    unfold surfaceKernelCutoff
    apply Real.smoothTransition.one_of_one_le
    have h:=mul_le_mul_of_nonneg_right hδ (show 0≤(j:ℝ)+1 by positivity)
    nlinarith only[hJ',h]
  simp[surfaceRegularizedAngle,hC,wedgeAngleScalar,wedgeActualGreen,real_inner_comm z y]

theorem actualProduct_regularized_radial_eventuallyEq {M:Set V}(hM:Hypersurface M)
    {weight t:ℝ}{k:ℝ→ℝ} (G:V→ℝ) {x:V}(hx:‖x‖=1)(hxM:x∉M):
    ∀ᶠ j:ℕ in atTop,gradient (radialExtension (surfaceRegularizedPotential M weight t k G j)) x=
      gradient (radialExtension (wedgeActualPotential M weight t k G)) x:=by
  have hx0:x≠0:=by intro h;rw[h] at hx;norm_num at hx
  have hr:ContinuousAt (radialRetraction:V→V) x:=(contDiffAt_radialRetraction (k:=1) hx0).continuousAt
  have hr':Tendsto (radialRetraction:V→V) (𝓝 x) (𝓝 x):=by
    simpa only[radialRetraction_eq_self_of_norm_eq_one hx] using hr.tendsto
  filter_upwards[actualProduct_regularized_eventuallyEq hM G hx hxM] with j hj
  have he:radialExtension (surfaceRegularizedPotential M weight t k G j)=ᶠ[𝓝 x]
      radialExtension (wedgeActualPotential M weight t k G):=hr'.eventually hj
  unfold gradient
  rw[he.fderiv_eq]

/-- Round-volume ball growth with all ambient centers and radii. The
sphere-centered geometric bound extends by a twofold ball inclusion. -/
theorem actualProduct_global_volume_growth (n:ℕ):
    ∃K:ℝ,0≤K∧∀x:E (n+2),∀s:ℝ,0<s→sphereVolume n (ball x s)≤ENNReal.ofReal (K*s^(n+1)):=by
  obtain ⟨C,hC,hRow⟩:=localChord_sphereVolume_growth n
  let μ:=sphereVolume n
  letI:IsFiniteMeasure μ:=finite_sphereVolume n
  let K:ℝ:=2^(n+1)*(C+μ.real univ)
  refine ⟨K,by dsimp[K];positivity,?_⟩
  intro x s hs
  by_cases h:s≤1/2
  · by_cases he:(ball x s∩unitSphere n).Nonempty
    · obtain ⟨y,hy,hyS⟩:=he
      have hInc:ball x s∩unitSphere n⊆closedBall y (2*s):=by
        intro z hz
        rw[mem_closedBall]
        linarith only[dist_triangle z x y,mem_ball.mp hz.1,mem_ball.mp hy,(show dist x y<s by rw[dist_comm];exact mem_ball.mp hy)]
      have hMeas:μ (ball x s)=μ (ball x s∩unitSphere n):=by
        change ((μHE[n+1]:Measure (E (n+2))).restrict (unitSphere n)) (ball x s)=((μHE[n+1]:Measure (E (n+2))).restrict (unitSphere n)) (ball x s∩unitSphere n)
        rw[Measure.restrict_apply measurableSet_ball,Measure.restrict_apply (measurableSet_ball.inter (isCompact_unitSphere n).measurableSet),inter_assoc,inter_self]
      rw[hMeas]
      refine (measure_mono hInc).trans ((hRow y hyS (2*s) (by positivity) (by linarith)).trans ?_)
      apply ENNReal.ofReal_le_ofReal
      rw[mul_pow]
      dsimp[K]
      have hMul:=mul_nonneg (show 0≤(2:ℝ)^(n+1) by positivity) (show 0≤μ.real univ*s^(n+1) by positivity)
      nlinarith only[hMul]
    · have he':ball x s∩unitSphere n=∅:=Set.not_nonempty_iff_eq_empty.mp he
      change ((μHE[n+1]:Measure (E (n+2))).restrict (unitSphere n)) (ball x s)≤_
      rw[Measure.restrict_apply measurableSet_ball,he',measure_empty]
      exact bot_le
  · have he:1≤(2*s)^(n+1):=one_le_pow₀ (by linarith [lt_of_not_ge h])
    refine (measure_mono (Set.subset_univ _)).trans ?_
    rw[←ENNReal.ofReal_toReal (measure_ne_top μ univ)]
    apply ENNReal.ofReal_le_ofReal
    calc
      μ.real univ≤μ.real univ*(2*s)^(n+1):=le_mul_of_one_le_right (by positivity) he
      _≤K*s^(n+1):=by rw[mul_pow];dsimp[K];nlinarith only[mul_nonneg (show 0≤(2:ℝ)^(n+1) by positivity) (show 0≤C*s^(n+1) by positivity)]

end YauGap.Hodge
