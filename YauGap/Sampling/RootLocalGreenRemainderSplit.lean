module

public import YauGap.Sampling.RootLocalGreenRemainder
public import YauGap.Sampling.LocalSphereCapPositiveEquation

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Rotation YauGap.Separation
open Metric Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace ContDiff Topology

variable {n : ℕ}

/-- True flat Poisson boundary kernel has a relative chord-Lipschitz
bound on the inner cap, with positive denominator at every boundary point. -/
theorem rootCapPoisson_diff {F : Type*} [NormedAddCommGroup F]
    {a R : ℝ} (ha : 0≤a) (hR : 0<R) (p x z y : F)
    (hx : x∈ball p (R/4)) (hz : z∈ball p (R/4)) (hy : y∈sphere p R) :
    |localReflectedPoisson a R p x y-localReflectedPoisson a R p z y|≤
      (4*(a+2)*3^(a+2)+1)*(dist x z/R)*localReflectedPoisson a R p z y := by
  let b:=a+2
  let s:=dist z y
  let t:=dist x y
  let X:=R^2-dist x p^2
  let Z:=R^2-dist z p^2
  let d:=dist x z
  have hx' := mem_ball.mp hx
  have hz' := mem_ball.mp hz
  have hy' := mem_sphere.mp hy
  have hsl : R/2≤s := by dsimp [s];linarith [dist_triangle y z p,dist_comm y z]
  have htl : R/2≤t := by dsimp [t];linarith [dist_triangle y x p,dist_comm y x]
  have hsu : s≤3*(R/2) := by dsimp [s];linarith [dist_triangle z p y,dist_comm p y]
  have hs : 0<s := by linarith
  have ht : 0<t := by linarith
  have hd : 0≤d:=dist_nonneg
  have hX : 0≤X := by dsimp [X];nlinarith [pow_le_pow_left₀ (dist_nonneg (x:=x) (y:=p)) hx'.le 2,sq_nonneg R]
  have hZ : R^2/2≤Z := by dsimp [Z];nlinarith [pow_le_pow_left₀ (dist_nonneg (x:=z) (y:=p)) hz'.le 2]
  have hZ0 : 0≤Z := (by positivity : 0≤R^2/2).trans hZ
  have hXZ : X≤2*Z := by dsimp [X];nlinarith [sq_nonneg (dist x p)]
  have hN : |X-Z|≤(d/R)*Z := by
    have hDs := rootDist_square_difference x z p
    rw [dist_comm p x,dist_comm p z] at hDs
    have hBound : dist x p+dist z p≤R/2 := by linarith
    have h' : |X-Z|≤R/2*d := by
      dsimp [X,Z,d]
      rw [show R^2-dist x p^2-(R^2-dist z p^2)=-(dist x p^2-dist z p^2) by ring,abs_neg]
      exact hDs.trans (mul_le_mul_of_nonneg_right hBound dist_nonneg)
    refine h'.trans ?_
    rw [show d/R*Z=(d*Z)/R by ring]
    apply (le_div_iff₀ hR).2
    nlinarith [mul_le_mul_of_nonneg_right hZ hd]
  have hDist : |t-s|≤d := by
    dsimp [s,t,d]
    rw [abs_le]
    constructor
    · have h:=dist_triangle z x y
      linarith [dist_comm z x]
    · linarith [dist_triangle x z y]
  have hPow : |t^(-b)-s^(-b)|≤(2*b*3^b)*(d/R)*s^(-b) := by
    have h := rootRpow_negative_diff (a:=b) (by dsimp [b];linarith) (show 0<R/2 by positivity) htl hsl
    have hRatio:=capInnerRow_rpow_ratio (a:=b) (by dsimp [b];linarith) hs
      (show 0<R/2 by positivity) (by norm_num : 0<(3:ℝ)) hsu
    have hE : (R/2)^(-b-1)=(R/2)^(-b)/(R/2) := by
      rw [Real.rpow_sub (show 0<R/2 by positivity),Real.rpow_one]
    calc
      _≤b*(R/2)^(-b-1)*|t-s|:=h
      _≤b*(R/2)^(-b-1)*d:=mul_le_mul_of_nonneg_left hDist (by dsimp [b];positivity)
      _=b*((R/2)^(-b)/(R/2))*d:=by rw [hE]
      _≤b*((3^b*s^(-b))/(R/2))*d:=by
        gcongr
      _=_:=by field_simp [hR.ne'] <;> ring
  unfold localReflectedPoisson
  change |X/t^b-Z/s^b|≤(4*b*3^b+1)*(d/R)*(Z/s^b)
  rw [div_eq_mul_inv,div_eq_mul_inv,←Real.rpow_neg ht.le,←Real.rpow_neg hs.le]
  have he : X*t^(-b)-Z*s^(-b)=X*(t^(-b)-s^(-b))+(X-Z)*s^(-b) := by ring
  rw [he]
  calc
    _≤|X*(t^(-b)-s^(-b))|+|(X-Z)*s^(-b)| := abs_add_le _ _
    _≤(2*Z)*((2*b*3^b)*(d/R)*s^(-b))+((d/R)*Z)*s^(-b) := by
      rw [abs_mul,abs_of_nonneg hX,abs_mul,abs_of_nonneg (Real.rpow_nonneg hs.le _)]
      exact add_le_add (mul_le_mul hXZ hPow (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hs.le _))
    _=_ := by ring

/-- Exact ambient chord-power correction for the actual conformal cap
Green integral. The diagonal is removed only using the actual atomless law. -/
theorem rootCapGreen_integral_split (n : ℕ) (hn : 2≤n)
    (η : Measure (E (n+2))) [IsFiniteMeasure η]
    (hη : ∀ᵐ y ∂η,y∈unitSphere n) (hAtom : ∀ z,η {z}=0)
    (hInt : ∀ x,Integrable (localConformalGreen n x) η)
    (p x : E (n+2)) (hp : ‖p‖=1) (hx : ‖x‖=1)
    {R : ℝ} (hR : 0<R) (hR1 : R≤1) (hxB : x∈ball p (R/4))
    (f : E (n+2)→ℝ) (hf : ContinuousOn f (unitSphere n)) :
    let D:=localSphereCapSet p R
    (∫ y in D,localSphereCapGreen n R p x y*f y ∂η)=
      (∫ y in D,localConformalGreen n x y*f y ∂η)-
      (∫ y in D,rootCapCorrectionSquare R p x y^(-localConformalExponent n)*f y ∂η) := by
  let D:=localSphereCapSet p R
  let τ:=localSphereCapLevel R
  let w:=localSphereReflection p x τ
  let A:=(localSphereReflectionFactor p x τ)^localConformalExponent n
  obtain ⟨C,hC⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hf
  have hFm := (local_integrable_continuousOn_sphere η hη f hf).1
  have hF : ∀ᵐ y ∂η,‖f y‖≤C := hη.mono hC
  have h1 : Integrable (fun y=>localConformalGreen n x y*f y) η := (hInt x).mul_bdd hFm hF
  have h2 : Integrable (fun y=>A*localConformalGreen n w y*f y) η := ((hInt w).const_mul A).mul_bdd hFm hF
  have hB : x∈ball p R := ball_subset_ball (by linarith) hxB
  have hOff : ∀ᵐ y ∂η.restrict D,y≠x := (ae_restrict_of_ae (ae_iff.mpr (by simpa using hAtom x)))
  have hCeq : ∀ᵐ y ∂η.restrict D,A*localConformalGreen n w y*f y=
      rootCapCorrectionSquare R p x y^(-localConformalExponent n)*f y := by
    filter_upwards [ae_restrict_mem (μ:=η) (measurableSet_localSphereCapSet p R),hOff] with y hy hne
    have hg := localSphereCapGreen_formula n p x y hp hx hy.2 hR hR1 hB (ball_subset_closedBall hy.1) hne
    change localConformalGreen n x y-A*localConformalGreen n w y=
      localConformalGreen n x y-rootCapCorrectionSquare R p x y^(-localConformalExponent n) at hg
    have he : A*localConformalGreen n w y=rootCapCorrectionSquare R p x y^(-localConformalExponent n) := by linarith
    rw [he]
  change (∫ y in D,localSphereCapGreen n R p x y*f y ∂η)=_
  calc
    _=∫ y in D,localConformalGreen n x y*f y-A*localConformalGreen n w y*f y ∂η := by
      apply integral_congr_ae
      exact ae_of_all _ fun y=>by unfold localSphereCapGreen;change (localConformalGreen n x y-A*localConformalGreen n w y)*f y=_;ring
    _=(∫ y in D,localConformalGreen n x y*f y ∂η)-(∫ y in D,A*localConformalGreen n w y*f y ∂η) :=
      integral_sub h1.restrict h2.restrict
    _=_:=by rw [integral_congr_ae hCeq]

/-- Split the actual signed representation, preserving actual charges,
all cap laws and same physical normalizer. No new PDE premise. -/
theorem rootCap_signed_representation_split (n : ℕ) (hn : 2≤n)
    {M : Set (E (n+2))} {c : Round n→Bool}
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    (B : Bool→E (n+2)→ℝ) (hB : ∀s,ContDiff ℝ ∞ (B s)) (hTrace : EqOn (B false) (B true) M)
    (hZ : ContinuousOn (glueSphereRegions M c B) (unitSphere n))
    (μ : Measure (E (n+2))) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ,y∈unitSphere n)
    (hAtom : ∀ z,μ {z}=0) (hInt : ∀ z,Integrable (localConformalGreen n z) μ)
    (U : Set (E (n+2))) (b : E (n+2)→ℝ) (hb : ContinuousOn b (unitSphere n))
    (hEq : localPositiveSourceDistribution μ U (glueSphereRegions M c B) b)
    {R : ℝ} (hR : 0<R) (hR1 : R≤1) (p : sphere (0 : E (n+2)) 1) [Nontrivial ((ℝ ∙ (p.val : E (n+2)))ᗮ : Submodule ℝ (E (n+2)))]
    (hU : closedBall p.val R∩unitSphere n⊆U)
    (x : E (n+2)) (hx : ‖x‖=1) (hxB : x∈ball p.val (R/4)) :
    let Z:=glueSphereRegions M c B
    let D:=localSphereCapSet p.val R
    let A:=localConformalMass n
    let G:=localConformalGreen n x
    let Q:=fun y=>rootCapCorrectionSquare R p.val x y^(-localConformalExponent n)
    localConformalNormalizer n p.val*Z x=
      (∫ y in D,G y*b y ∂μ)+A*(∫ y in D,G y*Z y ∂sphereVolume n)-
      ((∫ y in D,Q y*b y ∂μ)+A*(∫ y in D,Q y*Z y ∂sphereVolume n))+
      (∫ y,localSphereCapPoisson n R p.val x y*Z y ∂localSphereCapBoundaryMeasure n R p) := by
  let ν:=sphereVolume n
  let : IsFiniteMeasure ν:=finite_sphereVolume n
  have hp:=mem_sphere_zero_iff_norm.mp p.property
  have hν : ∀ᵐ y ∂ν,y∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hνAtom (z:E (n+2)) : ν {z}=0 := by simpa [ν,sphereVolume] using Absorption.sphereMeasure_singleton z
  have h' := localSphereCap_representation n hn hM hc B hB hTrace hZ μ hμ hAtom hInt U b hb hEq hR hR1 p hU x hx
    (ball_subset_ball (by linarith) hxB)
  dsimp only at h' ⊢
  rw [localSphereCapSet_restrict μ hμ p.val hp hR,localSphereCapSet_restrict ν hν p.val hp hR,
      rootCapGreen_integral_split n hn μ hμ hAtom hInt p.val x hp hx hR hR1 hxB b hb,
      rootCapGreen_integral_split n hn ν hν hνAtom (localConformal_sphere_integrable n hn) p.val x hp hx hR hR1 hxB _ hZ,
      rootConformalNormalizer_eq n x p.val hx hp] at h'
  linarith

end YauGap.Sampling
