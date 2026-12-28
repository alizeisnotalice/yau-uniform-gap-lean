module

public import YauGap.Sampling.RootLocalGreenRemainderSplit

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Rotation YauGap.Separation
open Metric Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace ContDiff Topology

variable {n : ℕ}

theorem rootCapCorrection_integrableOn (n : ℕ)
    (η : Measure (E (n+2))) [IsFiniteMeasure η]
    (hη : ∀ᵐ y ∂η,y∈unitSphere n) (hAtom : ∀ z,η {z}=0)
    (hInt : ∀ x,Integrable (localConformalGreen n x) η)
    (p x : E (n+2)) (hp : ‖p‖=1) (hx : ‖x‖=1)
    {R : ℝ} (hR : 0<R) (hR1 : R≤1) (hxB : x∈ball p (R/4))
    (f : E (n+2)→ℝ) (hf : ContinuousOn f (unitSphere n)) :
    IntegrableOn (fun y=>rootCapCorrectionSquare R p x y^(-localConformalExponent n)*f y)
      (localSphereCapSet p R) η := by
  let D:=localSphereCapSet p R
  obtain ⟨C,hC⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hf
  have h1 : Integrable (fun y=>localConformalGreen n x y*f y) η :=
    (hInt x).mul_bdd (local_integrable_continuousOn_sphere η hη f hf).1 (hη.mono hC)
  have h2 := localSphereCapGreen_mul_integrable n η hη hInt R p x f hf
  have hI : Integrable (fun y=>localConformalGreen n x y*f y-localSphereCapGreen n R p x y*f y) (η.restrict D):=
    h1.restrict.sub h2.restrict
  have hOff : ∀ᵐ y ∂η.restrict D,y≠x := ae_restrict_of_ae (ae_iff.mpr (by simpa using hAtom x))
  refine hI.congr ?_
  filter_upwards [ae_restrict_mem (μ:=η) (measurableSet_localSphereCapSet p R),hOff] with y hy hne
  have hg := localSphereCapGreen_formula n p x y hp hx hy.2 hR hR1
    (ball_subset_ball (by linarith) hxB) (ball_subset_closedBall hy.1) hne
  change localSphereCapGreen n R p x y=localConformalGreen n x y-rootCapCorrectionSquare R p x y^(-localConformalExponent n) at hg
  rw [hg]
  ring

theorem rootCapCorrection_scale {a R : ℝ} (hR : 0<R) :
    (a/2)*(R^2/16)^(-a/2-1)*(4*R)=(2*a*16^(a/2+1))*R^(-a-1) := by
  have hA : (R^2/16)^(-a/2-1)=R^(-a-2)*16^(a/2+1) := by
    rw [Real.div_rpow (sq_nonneg R) (by norm_num : 0≤(16:ℝ)),
        ←Real.rpow_natCast,←Real.rpow_mul hR.le]
    norm_num only [Nat.cast_ofNat]
    rw [show (2:ℝ)*(-a/2-1)=-a-2 by ring,show -a/2-1=-(a/2+1) by ring,
      Real.rpow_neg (by norm_num : 0≤(16:ℝ))]
    field_simp [(Real.rpow_pos_of_pos (by norm_num : 0<(16:ℝ)) (a/2+1)).ne']
    <;> ring
  rw [hA]
  have hB : R^(-a-2)*R=R^(-a-1) := by
    calc
      _=R^(-a-2)*R^(1:ℝ) := by rw [Real.rpow_one]
      _=_ := by rw [←Real.rpow_add hR];congr 1;ring
  calc
    _=(2*a*16^(a/2+1))*(R^(-a-2)*R) := by ring
    _=_:=by rw [hB]

theorem rootCapCorrection_integral_diff (n : ℕ) (hn : 2≤n)
    (η : Measure (E (n+2))) [IsFiniteMeasure η]
    (hη : ∀ᵐ y ∂η,y∈unitSphere n) (hAtom : ∀ z,η {z}=0)
    (hInt : ∀ x,Integrable (localConformalGreen n x) η)
    (p x z : E (n+2)) (hp : ‖p‖=1) (hx : ‖x‖=1) (hz : ‖z‖=1)
    {R B : ℝ} (hR : 0<R) (hR1 : R≤1) (hB : 0≤B)
    (hxB : x∈ball p (R/4)) (hzB : z∈ball p (R/4))
    (f : E (n+2)→ℝ) (hf : ContinuousOn f (unitSphere n))
    (hfB : ∀ y∈localSphereCapSet p R, |f y|≤B) :
    let D:=localSphereCapSet p R
    let a:=(n:ℝ)-1
    |(∫ y in D,rootCapCorrectionSquare R p x y^(-localConformalExponent n)*f y ∂η)-
     (∫ y in D,rootCapCorrectionSquare R p z y^(-localConformalExponent n)*f y ∂η)|≤
      (2*a*16^(a/2+1))*R^(-a-1)*B*dist x z*η.real D := by
  let D:=localSphereCapSet p R
  let a:=(n:ℝ)-1
  have ha : 0<a := by dsimp [a];exact sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have haE : localConformalExponent n=a/2 := by unfold localConformalExponent a;rfl
  have h1:=rootCapCorrection_integrableOn n η hη hAtom hInt p x hp hx hR hR1 hxB f hf
  have h2:=rootCapCorrection_integrableOn n η hη hAtom hInt p z hp hz hR hR1 hzB f hf
  let Q : E (n+2)→ℝ:=fun y=>(rootCapCorrectionSquare R p x y^(-localConformalExponent n)-
    rootCapCorrectionSquare R p z y^(-localConformalExponent n))*f y
  let K:=(2*a*16^(a/2+1))*R^(-a-1)*B*dist x z
  have hBound : ∀ᵐ y ∂η.restrict D,‖Q y‖≤K := by
    filter_upwards [ae_restrict_mem (μ:=η) (measurableSet_localSphereCapSet p R)] with y hy
    have hDiff:=rootCapCorrection_diff ha.le hR hR1 p x z y hxB hzB (ball_subset_closedBall hy.1)
    have hScale:=rootCapCorrection_scale (a:=a) hR
    have h' : |rootCapCorrectionSquare R p x y^(-a/2)-rootCapCorrectionSquare R p z y^(-a/2)|≤
      (2*a*16^(a/2+1))*R^(-a-1)*dist x z := by
      refine hDiff.trans_eq ?_
      rw [←mul_assoc,hScale]
    unfold Q K
    rw [Real.norm_eq_abs,abs_mul,haE,show -(a/2)=-a/2 by ring]
    exact (mul_le_mul h' (hfB y hy) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  change |(∫ y in D,rootCapCorrectionSquare R p x y^(-localConformalExponent n)*f y ∂η)-
    (∫ y in D,rootCapCorrectionSquare R p z y^(-localConformalExponent n)*f y ∂η)|≤K*η.real D
  rw [←integral_sub h1 h2]
  have he : (∫ y in D,rootCapCorrectionSquare R p x y^(-localConformalExponent n)*f y-
    rootCapCorrectionSquare R p z y^(-localConformalExponent n)*f y ∂η)=∫ y in D,Q y ∂η := by
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by dsimp [Q];ring
  rw [he]
  have hm:=norm_integral_le_of_norm_le_const hBound
  simpa only [Real.norm_eq_abs,integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_comm] using hm

/-- Constant solution in the actual reflected cap proves the boundary
Poisson total mass is bounded by the true pole normalization. -/
theorem rootCapPoisson_mass_le (n : ℕ) (hn : 2≤n)
    {M : Set (E (n+2))} {c : Round n→Bool}
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {R : ℝ} (hR : 0<R) (hR1 : R≤1) (p : sphere (0:E (n+2)) 1)
    [Nontrivial (localCapTangent (n:=n) p)] (x : E (n+2)) (hx : x∈localSphereCapSet p.val R) :
    (∫ y,localSphereCapPoisson n R p.val x y ∂localSphereCapBoundaryMeasure n R p)≤localConformalNormalizer n x := by
  let B:Bool→E (n+2)→ℝ:=fun _ _=>1
  have hEq1 : glueSphereRegions M c B=(fun _=>1) := by
    classical
    funext y
    by_cases hy:y∈region M c false <;> simp [glueSphereRegions,B,hy]
  have hZ : ContinuousOn (glueSphereRegions M c B) (unitSphere n) := by rw [hEq1];exact continuousOn_const
  have hEq : localPositiveSourceDistribution (0:Measure (E (n+2))) univ (glueSphereRegions M c B) (fun _=>0) := by
    intro φ hφ _
    rw [hEq1]
    simpa using integral_roundLaplacian_zero φ hφ
  have h := localSphereCap_representation n hn hM hc B (fun _=>contDiff_const) (fun _ _=>rfl) hZ
    (0:Measure (E (n+2))) (by simp) (by simp) (fun _=>integrable_zero_measure) univ (fun _=>0)
    continuousOn_const hEq hR hR1 p (subset_univ _) x hx.2 hx.1
  dsimp only at h
  rw [hEq1] at h
  simp only [mul_one,mul_zero,integral_zero,zero_add] at h
  have hν : ∀ᵐ y ∂sphereVolume n,y∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hp:=mem_sphere_zero_iff_norm.mp p.property
  rw [localSphereCapSet_restrict (sphereVolume n) hν p.val hp hR] at h
  let D:=localSphereCapSet p.val R
  have hatom : sphereVolume n {x}=0 := by simpa [sphereVolume] using Absorption.sphereMeasure_singleton x
  have hOff : ∀ᵐ y ∂(sphereVolume n).restrict D,y≠x := ae_restrict_of_ae (ae_iff.mpr (by simpa using hatom))
  have hG : 0≤∫ y in D,localSphereCapGreen n R p.val x y ∂sphereVolume n := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ:=sphereVolume n) (measurableSet_localSphereCapSet p.val R),hOff] with y hy hne
    exact localSphereCapGreen_nonneg n hn p.val x y hp hx.2 hy.2 hR hR1 hx.1 hy.1 hne.symm
  have hMass : 0≤localConformalMass n := by
    unfold localConformalMass localConformalExponent
    have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
    have ha : 0≤((n:ℝ)-1)/2 := by linarith
    exact mul_nonneg ha (by linarith)
  exact (le_add_of_nonneg_left (mul_nonneg hMass hG)).trans_eq h.symm

theorem rootCapPoisson_integral_diff (n : ℕ) (hn : 2≤n)
    (p : sphere (0:E (n+2)) 1) [Nontrivial (localCapTangent (n:=n) p)]
    {R B : ℝ} (hR : 0<R) (hR1 : R≤1) (hB : 0≤B)
    (x z : E (n+2)) (hx : x∈localSphereCapSet p.val (R/4)) (hz : z∈localSphereCapSet p.val (R/4))
    (f : E (n+2)→ℝ) (hf : ContinuousOn f (unitSphere n))
    (hfB : ∀ y∈localSphereCapBoundarySet p.val R, |f y|≤B) :
    let κ:=localSphereCapBoundaryMeasure n R p
    let a:=(n:ℝ)-1
    |(∫ y,localSphereCapPoisson n R p.val x y*f y ∂κ)-
      (∫ y,localSphereCapPoisson n R p.val z y*f y ∂κ)|≤
      (4*(a+2)*3^(a+2)+1)*(dist x z/R)*B*(∫ y,localSphereCapPoisson n R p.val z y ∂κ) := by
  let κ:=localSphereCapBoundaryMeasure n R p
  let a:=(n:ℝ)-1
  let C:=(4*(a+2)*3^(a+2)+1)*(dist x z/R)*B
  have ha : 0<a:=by dsimp [a];exact sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have hp:=mem_sphere_zero_iff_norm.mp p.property
  have hx' : x∈localSphereCapSet p.val R := ⟨ball_subset_ball (by linarith) hx.1,hx.2⟩
  have hz' : z∈localSphereCapSet p.val R := ⟨ball_subset_ball (by linarith) hz.1,hz.2⟩
  have hIx:=localSphereCapPoisson_mul_integrable n hn p hR hR1 x hx' f hf
  have hIz:=localSphereCapPoisson_mul_integrable n hn p hR hR1 z hz' f hf
  have hIp:=localSphereCapPoisson_mul_integrable n hn p hR hR1 z hz' (fun _=>1) continuousOn_const
  have hP : Integrable (localSphereCapPoisson n R p.val z) κ := by simpa using hIp
  have hκ:=localSphereCapBoundaryMeasure_on_boundary n p hR hR1
  let Q:=fun y=>(localSphereCapPoisson n R p.val x y-localSphereCapPoisson n R p.val z y)*f y
  have hBound : ∀ᵐ y ∂κ,‖Q y‖≤C*localSphereCapPoisson n R p.val z y := by
    filter_upwards [hκ] with y hy
    have hD:=rootCapPoisson_diff ha.le hR p.val x z y hx.1 hz.1 hy.1
    have hFx:=localSphereCapPoisson_formula n hn p.val x y hp hx.2 hy.2 hR hR1 hx'.1 hy.1
    have hFz:=localSphereCapPoisson_formula n hn p.val z y hp hz.2 hy.2 hR hR1 hz'.1 hy.1
    have hP0 : 0≤localReflectedPoisson a R p.val z y := by
      unfold localReflectedPoisson
      exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (mem_ball.mp hz'.1).le 2)) (Real.rpow_nonneg dist_nonneg _)
    unfold Q C
    rw [Real.norm_eq_abs,abs_mul,hFx,hFz,←mul_sub,abs_mul,abs_of_nonneg (by exact ha.le)]
    calc
      _≤a*((4*(a+2)*3^(a+2)+1)*(dist x z/R)*localReflectedPoisson a R p.val z y)*B :=
        mul_le_mul (mul_le_mul_of_nonneg_left hD ha.le) (hfB y hy) (abs_nonneg _) (mul_nonneg ha.le (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hP0))
      _=_:=by ring
  change |(∫ y,localSphereCapPoisson n R p.val x y*f y ∂κ)-(∫ y,localSphereCapPoisson n R p.val z y*f y ∂κ)|≤C*_
  rw [←integral_sub hIx hIz]
  have he : (∫ y,localSphereCapPoisson n R p.val x y*f y-localSphereCapPoisson n R p.val z y*f y ∂κ)=∫ y,Q y ∂κ := by
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by dsimp [Q];ring
  rw [he]
  have hm:=norm_integral_le_of_norm_le (hP.const_mul C) hBound
  simpa only [Real.norm_eq_abs,integral_const_mul] using hm

end YauGap.Sampling
