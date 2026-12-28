module
public import YauGap.Limit.ActualPoissonSmoothChargeWeakJet
public import YauGap.Rotation.ExponentialPoissonScalarDistribution

@[expose] public noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation

namespace YauGap.Limit

variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V
local notation "VolMass" => Measure.real (roundVolume n) univ

theorem smoothRoundField_divergence_contOn {Y:V→V}(hY:ContDiff ℝ ∞ Y):
    ContinuousOn (sphereDivergence (radialTangentField Y)) (sphere 0 1):=by
  intro x hx
  have hx0:x≠0:=by intro h; have h1:=mem_sphere_zero_iff_norm.mp hx; simp [h] at h1
  exact (continuousAt_sphereDivergence_of_contDiffAt ((contDiffAt_radialTangentField hx0 hY.contDiffAt).of_le (by simp))).continuousWithinAt

theorem actual_sphereJet_weak_first_normalized (q:sphereMeanZeroSpace n)
    {Y:V→V}(hY:ContDiff ℝ ∞ Y)(hYt:∀x,‖x‖=1→⟪x,Y x⟫_ℝ=0):
    (∫x:S,⟪sphereGradientVolume n q x,Y x⟫_ℝ∂ρ)+
      ∫x:S,sphereScalarVolume n q x*sphereDivergence (radialTangentField Y) x∂ρ=0:=by
  have hD : AEStronglyMeasurable (sphereDivergence (radialTangentField Y)) (sphereVolume n):=by
    rw [sphereVolume_eq_hausdorff_restrict]
    exact (smoothRoundField_divergence_contOn hY).aestronglyMeasurable isClosed_sphere.measurableSet
  rw [integral_sphericalProbability_ambient_ae _ ((Lp.aestronglyMeasurable _).inner hY.continuous.aestronglyMeasurable),
    integral_sphericalProbability_ambient_ae (fun x=>sphereScalarVolume n q x*sphereDivergence (radialTangentField Y) x) ((Lp.aestronglyMeasurable (sphereScalarVolume n q)).mul hD),
    ←mul_add,actual_sphereJet_weak_first q hY hYt,mul_zero]

theorem actual_sphereJet_weak_scalar_normalized (hM:Hypersurface M)
    (b:V→ℝ)(hb:ContDiff ℝ ∞ b)(φ:V→ℝ)(hφ:ContDiff ℝ ∞ φ):
    let G:=surfaceL2 hM b hb.continuous
    let q:=spherePoissonJet hM G
    (∫x:S,⟪sphereGradientVolume n q x,roundGradient φ x⟫_ℝ∂ρ)=
      (∫x:S,b x*φ x∂sphericalSurfaceMeasure M)-
        spherePoissonCompensation G*(∫x:S,φ x∂ρ):=by
  let G:=surfaceL2 hM b hb.continuous
  let q:=spherePoissonJet hM G
  have hW:=spherePoissonJet_weak hM (YauGap.Normal.trace_bound hM) G φ hφ
  have he1 : (∫x,⟪sideGradientL2 (unitSphere n) q.val x,roundGradient φ x⟫_ℝ∂sphereVolume n)=
      ∫x,⟪sphereGradientVolume n q x,roundGradient φ x⟫_ℝ∂sphereVolume n :=by
    apply integral_congr_ae
    filter_upwards [Frequency.frequency_sphereGradientVolume_ae q] with x hx
    rw [hx]
  have he2 : (∫x,G x*φ x∂surfaceMeasure M)=∫x,b x*φ x∂surfaceMeasure M := by
    apply integral_congr_ae
    filter_upwards [surfaceL2_ae hM b hb.continuous] with x hx
    rw [hx]
  rw [he1,he2] at hW
  have hG : AEStronglyMeasurable (fun x=>⟪sphereGradientVolume n q x,roundGradient φ x⟫_ℝ) (sphereVolume n) :=
    (Lp.aestronglyMeasurable _).inner (continuous_roundGradient (hφ.of_le (by simp))).aestronglyMeasurable
  change _=_
  rw [integral_sphericalProbability_ambient_ae _ hG,
    integral_sphericalSurfaceMeasure_ae hM (fun x=>b x*φ x) (hb.continuous.aestronglyMeasurable.mul hφ.continuous.aestronglyMeasurable),
    integral_sphericalProbability_ambient_ae _ hφ.continuous.aestronglyMeasurable,hW]
  ring

theorem actual_poisson_compensation_eq (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {d:ℝ}(F:ActualSmoothPoissonCharge M c d):
    spherePoissonCompensation (surfaceL2 hM F.b F.hb.continuous)=d:=by
  have hh:=poissonCharge_mass hM hc F.hf F.radial F.laplace F.trace F.charge F.hb
  rw [integral_sphericalSurfaceMeasure_ae hM _ F.hb.continuous.aestronglyMeasurable] at hh
  have hMass : VolMass=(sphereVolume n).real univ:=by
    rw [←map_roundVolume n]
    simp [Measure.real,Measure.map_apply measurable_subtypeVal]
  unfold spherePoissonCompensation
  rw [integral_congr_ae (surfaceL2_ae hM F.b F.hb.continuous),←hMass,div_eq_mul_inv,mul_comm]
  exact hh

/-- The regular gradient in every actual smooth compensated pair is the
canonical variational gradient, even when the global trace extension is
only specified by the local chamber smoothness.  The scalar distributional
uniqueness on the sphere and weak first derivative identify it. -/
theorem actual_chamber_p_canonical (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {d:ℝ}(F:ActualSmoothPoissonCharge M c d) :
    (sphereGradientVolume n (spherePoissonJet hM (surfaceL2 hM F.b F.hb.continuous)):V→V)
      =ᵐ[sphereVolume n] actualChamberP M c F.f:=by
  let q:=spherePoissonJet hM (surfaceL2 hM F.b F.hb.continuous)
  let u(x:S):ℝ:=sphereScalarVolume n q x
  let f(x:S):ℝ:=poissonScalarField M c F.f x
  let p(x:S):V:=sphereGradientVolume n q x
  let v(x:S):V:=poissonVectorField M c F.f x
  have hu:MemLp u 2 ρ:=normalizedPullback_mem measurable_subtypeVal sphericalProbability_map_ambient
    (ENNReal.inv_ne_top.mpr (ENNReal.toReal_pos_iff.mp (roundVolume_mass_pos n)).1.ne') (sphereScalarVolume n q)
  obtain ⟨hf,A,hA,hFb⟩:=poissonScalar_measurable_bounded hM hc F.hf
  have hfI : Integrable f ρ:=Integrable.of_bound hf.aestronglyMeasurable A (ae_of_all _ hFb)
  have huI:=hu.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  let z(x:S):ℝ:=u x-f x
  have hzI:Integrable z ρ:=huI.sub hfI
  have hComp:=actual_poisson_compensation_eq hM hc F
  have hDiv(φ:V→ℝ)(hφ:ContDiff ℝ ∞ φ):
      (∫x:S,⟪p x,roundGradient φ x⟫_ℝ∂ρ)=∫x:S,⟪v x,roundGradient φ x⟫_ℝ∂ρ:=by
    have h1:=actual_sphereJet_weak_scalar_normalized hM F.b F.hb φ hφ
    have h2:=normalized_poisson_scalar_weak hM hc F.hf F.radial F.laplace F.hb F.charge hφ
    dsimp only at h1
    rw [hComp] at h1
    change (∫x:S,⟪p x,roundGradient φ x⟫_ℝ∂ρ)=_ at h1
    change (∫x:S,⟪v x,roundGradient φ x⟫_ℝ∂ρ)+_= _ at h2
    linarith
  have hScalar(φ:V→ℝ)(hφ:ContDiff ℝ ∞ φ):
      (∫x:S,u x*roundLaplacian φ x∂ρ)=∫x:S,f x*roundLaplacian φ x∂ρ:=by
    have hφG:ContDiff ℝ ∞ (roundGradient φ):=contDiff_iff_contDiffAt.mpr
      fun _=>contDiffAt_sphereProjectedGradient_of_contDiffAt hφ.contDiffAt
    have h1:=actual_sphereJet_weak_first_normalized q hφG
      (fun _ h=>inner_sphereProjectedGradient_position h)
    have h2:=normalized_poisson_scalar_gradient hM hc F.hf F.trace hφG
      (fun _ h=>inner_sphereProjectedGradient_position h)
    have he (x:S):sphereDivergence (radialTangentField (roundGradient φ)) x=roundLaplacian φ x:=
      sphereDivergence_radial_roundGradient hφ (mem_sphere_zero_iff_norm.mp x.property)
    simp_rw [he] at h1 h2
    linarith [hDiv φ hφ]
  have hLap (φ:SmoothSphereTests n):∫x:S,z x*roundLaplacian φ.val x∂ρ=0:=by
    let g:=roundLaplaceLinear n φ
    obtain ⟨L,hL,hB⟩:=continuous_sphere_bounded g.continuous
    have hUi:Integrable (fun x:S=>u x*roundLaplacian φ.val x) ρ:=
      huI.mul_bdd g.continuous.aestronglyMeasurable (ae_of_all _ hB)
    have hFi:Integrable (fun x:S=>f x*roundLaplacian φ.val x) ρ:=
      hfI.mul_bdd g.continuous.aestronglyMeasurable (ae_of_all _ hB)
    simp only [z,sub_mul]
    rw [integral_sub hUi hFi,hScalar φ.val φ.property,sub_self]
  have hconst:=sphere_L1_distributional_constant hzI hLap
  let L:=∫x:S,z x∂ρ
  have hPair (Y:V→V)(hY:ContDiff ℝ ∞ Y)(hYt:∀x,‖x‖=1→⟪x,Y x⟫_ℝ=0):
      (∫x:S,⟪p x,Y x⟫_ℝ∂ρ)=∫x:S,⟪v x,Y x⟫_ℝ∂ρ:=by
    let D(x:S):ℝ:=sphereDivergence (radialTangentField Y) x
    have hDcont:Continuous D:= (smoothRoundField_divergence_contOn hY).comp_continuous
      continuous_subtypeVal (fun x=>x.property)
    obtain ⟨C,hC,hDB⟩:=continuous_sphere_bounded hDcont
    have huD:=huI.mul_bdd hDcont.aestronglyMeasurable (ae_of_all _ hDB)
    have hfD:=hfI.mul_bdd hDcont.aestronglyMeasurable (ae_of_all _ hDB)
    have hZeroD:(∫x:S,D x∂ρ)=0:=by
      have h:=integral_sphereDivergence_eq_zero_of_punctured
        (W:=radialTangentField Y) (fun x hx=>contDiffAt_radialTangentField hx hY.contDiffAt)
        (fun _ _=>inner_radialTangentField_position _ _)
      have hMeas:AEStronglyMeasurable (sphereDivergence (radialTangentField Y)) (sphereVolume n):=by
        rw [sphereVolume_eq_hausdorff_restrict]
        exact (smoothRoundField_divergence_contOn hY).aestronglyMeasurable isClosed_sphere.measurableSet
      change (∫x:S,sphereDivergence (radialTangentField Y) x∂ρ)=0
      rw [integral_sphericalProbability_ambient_ae _ hMeas,sphereVolume_eq_hausdorff_restrict,h,mul_zero]
    have hDiff:(∫x:S,u x*D x∂ρ)-(∫x:S,f x*D x∂ρ)=0:=by
      rw [←integral_sub huD hfD]
      have hEq :(fun x:S=>u x*D x-f x*D x)=ᵐ[ρ] fun x=>L*D x:=by
        filter_upwards [hconst] with x hx
        have he : u x-f x=L:=hx
        rw [←sub_mul,he]
      change (∫x:S,u x*D x-f x*D x∂ρ)=0
      rw [integral_congr_ae hEq,integral_const_mul,hZeroD,mul_zero]
    have h1:=actual_sphereJet_weak_first_normalized q hY hYt
    have h2:=normalized_poisson_scalar_gradient hM hc F.hf F.trace hY hYt
    linarith
  have hPairAll (Y:V→V)(hY:ContDiff ℝ ∞ Y):
      (∫x:S,⟪p x,Y x⟫_ℝ∂ρ)=∫x:S,⟪v x,Y x⟫_ℝ∂ρ:=by
    let Z(x:V):V:=roundProjection x (Y x)
    have hZ:ContDiff ℝ ∞ Z:=hY.sub ((hY.inner ℝ contDiff_id).smul contDiff_id)
    have hZt(x:V)(hx:‖x‖=1):⟪x,Z x⟫_ℝ=0:=by
      unfold Z roundProjection
      rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hx,one_pow,mul_one,real_inner_comm x _,sub_self]
    have hEqp : (∫x:S,⟪p x,Y x⟫_ℝ∂ρ)=∫x:S,⟪p x,Z x⟫_ℝ∂ρ:=by
      change (∫x:S,⟪sphereGradientVolume n q x,Y x⟫_ℝ∂ρ)=∫x:S,⟪sphereGradientVolume n q x,Z x⟫_ℝ∂ρ
      rw [integral_sphericalProbability_ambient_ae _ ((Lp.aestronglyMeasurable _).inner hY.continuous.aestronglyMeasurable),
        integral_sphericalProbability_ambient_ae _ ((Lp.aestronglyMeasurable _).inner hZ.continuous.aestronglyMeasurable),
        actual_sphereJet_tangent_test q hY]
    have hEqv : (∫x:S,⟪v x,Y x⟫_ℝ∂ρ)=∫x:S,⟪v x,Z x⟫_ℝ∂ρ:=by
      apply integral_congr_ae
      exact ae_of_all _ fun x=>by
        change ⟪v x,Y x⟫_ℝ=⟪v x,Z x⟫_ℝ
        have ht:⟪v x,(x:V)⟫_ℝ=0:=by
          change ⟪glueSphereRegions M c (fun s=>radialTangentField (gradient (F.f s))) x,(x:V)⟫_ℝ=0
          unfold glueSphereRegions Set.piecewise
          split <;> exact (real_inner_comm _ _).trans (inner_radialTangentField_position _ _)
        unfold Z roundProjection
        rw [inner_sub_right,real_inner_smul_right,ht,mul_zero,sub_zero]
    rw [hEqp,hEqv]
    exact hPair Z hZ hZt
  let p0:=sphereGradientVolume n q
  let v0:=actualChamberP M c F.f
  have hp0m:=Lp.memLp p0
  have hv0m:=actualChamberP_memLp hM hc F.hf
  letI:IsFiniteMeasure (sphereVolume n):=finite_sphereVolume n
  have hWeak(Y:V→V)(hY:ContDiff ℝ ∞ Y):
      (∫x,⟪p0 x,Y x⟫_ℝ∂sphereVolume n)=∫x,⟪v0 x,Y x⟫_ℝ∂sphereVolume n:=by
    have hh:=hPairAll Y hY
    change (∫x:S,⟪p0 x,Y x⟫_ℝ∂ρ)=∫x:S,⟪v0 x,Y x⟫_ℝ∂ρ at hh
    rw [integral_sphericalProbability_ambient_ae _ (hp0m.aestronglyMeasurable.inner hY.continuous.aestronglyMeasurable),
      integral_sphericalProbability_ambient_ae _ (hv0m.aestronglyMeasurable.inner hY.continuous.aestronglyMeasurable)] at hh
    exact mul_left_cancel₀ (inv_ne_zero (roundVolume_mass_pos n).ne') hh
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hCompZero(i:Fin (n+2)):∀ᵐ x∂sphereVolume n,⟪p0 x-v0 x,e i⟫_ℝ=0:=by
    let U(x:V):ℝ:=⟪p0 x-v0 x,e i⟫_ℝ
    have hU:Integrable U (sphereVolume n):=
      ((hp0m.sub hv0m).integrable (by norm_num : (1:ℝ≥0∞)≤2)).inner_const _
    have hZ:=ae_eq_zero_of_integral_contDiff_smul_eq_zero hU.locallyIntegrable (by
      intro φ hφ hcs
      let Y(x:V):V:=φ x • e i
      have hY:ContDiff ℝ ∞ Y:=hφ.smul contDiff_const
      have hh:=hWeak Y hY
      simp only [smul_eq_mul,U,inner_sub_left,mul_sub]
      have hpI:Integrable (fun x=>φ x*⟪p0 x,e i⟫_ℝ) (sphereVolume n):=by
        obtain ⟨C,hC⟩:=hφ.continuous.bounded_above_of_compact_support hcs
        exact ((hp0m.integrable (by norm_num : (1:ℝ≥0∞)≤2)).inner_const _).bdd_mul
          hφ.continuous.aestronglyMeasurable (ae_of_all _ hC)
      have hvI:Integrable (fun x=>φ x*⟪v0 x,e i⟫_ℝ) (sphereVolume n):=by
        obtain ⟨C,hC⟩:=hφ.continuous.bounded_above_of_compact_support hcs
        exact ((hv0m.integrable (by norm_num : (1:ℝ≥0∞)≤2)).inner_const _).bdd_mul
          hφ.continuous.aestronglyMeasurable (ae_of_all _ hC)
      rw [integral_sub hpI hvI]
      simpa only [Y,real_inner_smul_right] using sub_eq_zero.mpr hh)
    exact hZ
  have hAE : p0=ᵐ[sphereVolume n] v0:=by
    filter_upwards [ae_all_iff.mpr hCompZero] with x hx
    apply e.repr.injective
    ext i
    rw [e.repr_apply_apply,e.repr_apply_apply]
    have h:=hx i
    rw [inner_sub_left] at h
    exact (real_inner_comm _ _).trans ((sub_eq_zero.mp h).trans (real_inner_comm _ _))
  exact hAE

theorem actual_chamber_p_normalized_canonical (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {d:ℝ}(F:ActualSmoothPoissonCharge M c d) :
    (fun x:S=>sphereGradientVolume n (spherePoissonJet hM (surfaceL2 hM F.b F.hb.continuous)) x)
      =ᵐ[ρ] poissonVectorField M c F.f :=
  normalizedPullback_transfer measurable_subtypeVal sphericalProbability_map_ambient (actual_chamber_p_canonical hM hc F)

theorem actual_chamber_p_eq_canonical (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {d:ℝ}(F:ActualSmoothPoissonCharge M c d):
    F.p hM hc=sphereGradientVolume n (spherePoissonJet hM (F.bL2 hM)):=by
  apply Lp.ext
  exact (actualChamberPL2_ae hM hc F.hf).trans (actual_chamber_p_canonical hM hc F).symm

/-- Arbitrary smooth charges have canonical variational gradients along the
true smooth compensated approximants; their regular Hessians converge
strongly in volume L². -/
theorem exists_actual_smooth_charge_approx_canonical
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {b:V→ℝ}(hb:ContDiff ℝ ∞ b):
    let d:=(∫q,b q∂surfaceMeasure M)/(sphereVolume n).real univ
    ∃ (F:ℕ→ActualSmoothPoissonCharge M c d)
      (T:Lp (CovariantTensor n) 2 (sphereVolume n)),
      Tendsto (fun j=>(F j).bL2 hM) atTop (𝓝 (surfaceL2 hM b hb.continuous)) ∧
      Tendsto (fun j=>(F j).J hM) atTop (𝓝 (surfaceGradientL2 hM b (hb.of_le (by simp)))) ∧
      Tendsto (fun j=>(F j).p hM hc) atTop
        (𝓝 (sphereGradientVolume n (spherePoissonJet hM (surfaceL2 hM b hb.continuous)))) ∧
      Tendsto (fun j=>(F j).T hM hc) atTop (𝓝 T) := by
  obtain ⟨F,p,T,hb',hJ,hP,hT⟩:=exists_actual_smooth_charge_approx hM hc hn hb
  have h:=((sphereGradientVolume n).continuous.tendsto _).comp
    (((spherePoissonJet hM).continuous.tendsto _).comp hb')
  refine ⟨F,T,hb',hJ,?_,hT⟩
  exact h.congr' (Eventually.of_forall fun j=>(actual_chamber_p_eq_canonical hM hc (F j)).symm)

end YauGap.Limit
