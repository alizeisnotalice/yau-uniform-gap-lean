module

public import YauGap.Sampling.LocalSphereCapRepresentation
public import YauGap.Sampling.RootCapInnerRow
public import YauGap.Rotation.ExponentialSphereHausdorff
public import YauGap.Limit.RescaledMovingChart

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Rotation
open Metric Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace ContDiff Topology

variable {n : ℕ}

theorem rootConformalNormalizer_eq (n : ℕ) (p q : E (n+2)) (hp : ‖p‖=1) (hq : ‖q‖=1) :
    localConformalNormalizer n p=localConformalNormalizer n q := by
  obtain ⟨e,he⟩:=YauGap.Limit.exists_sphere_isometry_map hp hq
  let f : RoundSphere n→ℝ:=fun y=>localConformalGreen n q y
  have hf : Measurable f:=(measurable_localConformalGreen n q).comp measurable_subtypeVal
  have hm:=measurePreserving_roundVolume (n:=n) e
  have heq (y:RoundSphere n) : f (sphereIsometryMap e y)=localConformalGreen n p y := by
    change localConformalGreen n q (e (y:E (n+2)))=localConformalGreen n p y
    unfold localConformalGreen
    rw [←he,e.dist_map]
  have hInt : (∫ y,f (sphereIsometryMap e y) ∂roundVolume n)=(∫ y,f y ∂roundVolume n) := by
    rw [←integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable,hm.map_eq]
  unfold localConformalNormalizer
  congr 1
  rw [←map_roundVolume n,integral_map measurable_subtypeVal.aemeasurable (measurable_localConformalGreen n p).aestronglyMeasurable,
     integral_map measurable_subtypeVal.aemeasurable (measurable_localConformalGreen n q).aestronglyMeasurable]
  calc
    _=∫ y,f (sphereIsometryMap e y) ∂roundVolume n := integral_congr_ae (ae_of_all _ (fun y=>(heq y).symm))
    _=_ := hInt

/-- Uniform inverse-power Lipschitz estimate above a strictly positive
distance-square floor. -/
theorem rootRpow_negative_diff {a L x y : ℝ} (ha : 0≤a) (hL : 0<L)
    (hx : L≤x) (hy : L≤y) :
    |x^(-a)-y^(-a)|≤a*L^(-a-1)*|x-y| := by
  let s:=Ici L
  let f:=fun t:ℝ=>t^(-a)
  have hPos (t:ℝ) (ht:t∈s) : 0<t := hL.trans_le ht
  have hf (t:ℝ) (ht:t∈s) : DifferentiableAt ℝ f t :=
    (Real.hasDerivAt_rpow_const (p:= -a) (Or.inl (hPos t ht).ne')).differentiableAt
  have hb (t:ℝ) (ht:t∈s) : ‖deriv f t‖≤a*L^(-a-1) := by
    rw [(Real.hasDerivAt_rpow_const (p:= -a) (Or.inl (hPos t ht).ne')).deriv,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg ha,abs_of_nonneg (Real.rpow_nonneg (hPos t ht).le _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hL ht (by linarith)) ha
  have hh:=Convex.norm_image_sub_le_of_norm_deriv_le hf hb (convex_Ici L) hy hx
  simpa [f,Real.norm_eq_abs] using hh

/-- Exact denominator of the true reflected correction. -/
noncomputable def rootCapCorrectionSquare {F : Type*} [NormedAddCommGroup F]
    (R : ℝ) (p x y : F) : ℝ :=
  dist y x^2+(R^2-dist x p^2)*(R^2-dist y p^2)/(R^2*(1-R^2/4))

theorem rootCapCorrectionSquare_lower {F : Type*} [NormedAddCommGroup F]
    {R : ℝ} (hR : 0<R) (hR1 : R≤1) (p x y : F)
    (hx : x∈ball p (R/4)) (hy : y∈closedBall p R) :
    R^2/16≤rootCapCorrectionSquare R p x y := by
  have hx' := mem_ball.mp hx
  have hy' := mem_closedBall.mp hy
  have hDen : 0<R^2*(1-R^2/4) := by
    have h : R^2≤1 := by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hR1)]
    exact mul_pos (sq_pos_of_pos hR) (by linarith)
  have hx2 : dist x p^2≤R^2/16 := by
    nlinarith [pow_le_pow_left₀ (dist_nonneg (x:=x) (y:=p)) hx'.le 2]
  have hy2 := pow_le_pow_left₀ (dist_nonneg (x:=y) (y:=p)) hy' 2
  unfold rootCapCorrectionSquare
  by_cases h : R/2≤dist y p
  · have hxy : R/4≤dist y x := by linarith [dist_triangle y x p]
    have hxy2 := pow_le_pow_left₀ (by positivity : 0≤R/4) hxy 2
    have hP : 0≤(R^2-dist x p^2)*(R^2-dist y p^2)/(R^2*(1-R^2/4)) :=
      div_nonneg (mul_nonneg (by nlinarith [sq_nonneg R]) (sub_nonneg.mpr hy2)) hDen.le
    nlinarith
  · have hy4 : dist y p^2≤R^2/4 := by
      nlinarith [pow_le_pow_left₀ (dist_nonneg (x:=y) (y:=p)) (le_of_not_ge h) 2]
    have hP : R^2/16≤(R^2-dist x p^2)*(R^2-dist y p^2)/(R^2*(1-R^2/4)) := by
      apply (le_div_iff₀ hDen).2
      have hA : 3*R^2/4≤R^2-dist x p^2 := by nlinarith [sq_nonneg R]
      have hB : 3*R^2/4≤R^2-dist y p^2 := by linarith
      have hAB := mul_le_mul hA hB (by positivity : 0≤3*R^2/4) (by linarith [sq_nonneg R] : 0≤R^2-dist x p^2)
      have hSmall : R^2/16*(R^2*(1-R^2/4))≤(3*R^2/4)*(3*R^2/4) := by
        nlinarith [sq_nonneg (R^2),mul_nonneg (sq_nonneg (R^2)) (sq_nonneg R)]
      exact hSmall.trans hAB
    linarith [sq_nonneg (dist y x)]

theorem rootDist_square_difference {F : Type*} [PseudoMetricSpace F] (x z y : F) :
    |dist y x^2-dist y z^2|≤(dist y x+dist y z)*dist x z := by
  have h : |dist y x-dist y z|≤dist x z := by
    rw [abs_le]
    constructor
    · linarith only [dist_triangle y x z]
    · have hT:=dist_triangle y z x
      rw [dist_comm z x] at hT
      linarith only [hT]
  rw [show dist y x^2-dist y z^2=(dist y x-dist y z)*(dist y x+dist y z) by ring,
    abs_mul,abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
  calc
    _≤dist x z*(dist y x+dist y z):=mul_le_mul_of_nonneg_right h (add_nonneg dist_nonneg dist_nonneg)
    _=_:=by ring

theorem rootCapCorrectionSquare_diff {F : Type*} [NormedAddCommGroup F]
    {R : ℝ} (hR : 0<R) (hR1 : R≤1) (p x z y : F)
    (hx : x∈ball p (R/4)) (hz : z∈ball p (R/4)) (hy : y∈closedBall p R) :
    |rootCapCorrectionSquare R p x y-rootCapCorrectionSquare R p z y|≤4*R*dist x z := by
  have hx' := mem_ball.mp hx
  have hz' := mem_ball.mp hz
  have hy' := mem_closedBall.mp hy
  have hT : dist y x+dist y z≤5*R/2 := by linarith [dist_triangle y p x,dist_triangle y p z,dist_comm p x,dist_comm p z]
  have hT' : dist p x+dist p z≤R/2 := by linarith [dist_comm p x,dist_comm p z]
  have hA : |dist y x^2-dist y z^2|≤5*R/2*dist x z :=
    (rootDist_square_difference x z y).trans (mul_le_mul_of_nonneg_right hT dist_nonneg)
  have hB : |dist x p^2-dist z p^2|≤R/2*dist x z := by
    rw [dist_comm x p,dist_comm z p]
    exact (rootDist_square_difference x z p).trans (mul_le_mul_of_nonneg_right hT' dist_nonneg)
  let k:=(R^2-dist y p^2)/(R^2*(1-R^2/4))
  have hD : 0<R^2*(1-R^2/4) := by
    have h : R^2≤1 := by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hR1)]
    exact mul_pos (sq_pos_of_pos hR) (by linarith)
  have hk : 0≤k := div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg hy' 2)) hD.le
  have hk' : k≤2 := by
    dsimp [k]
    apply (div_le_iff₀ hD).2
    have h : R^2≤1 := by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hR1)]
    nlinarith [sq_nonneg (dist y p),mul_nonneg (sq_nonneg R) (sub_nonneg.mpr h)]
  have hEq : rootCapCorrectionSquare R p x y-rootCapCorrectionSquare R p z y=
      (dist y x^2-dist y z^2)-k*(dist x p^2-dist z p^2) := by
    unfold rootCapCorrectionSquare k;ring
  rw [hEq]
  calc
    _≤|dist y x^2-dist y z^2|+|k*(dist x p^2-dist z p^2)| := abs_sub _ _
    _≤5*R/2*dist x z+2*(R/2*dist x z) := by
      rw [abs_mul,abs_of_nonneg hk]
      exact add_le_add hA (mul_le_mul hk' hB (abs_nonneg _) (by norm_num))
    _≤_ := by nlinarith [mul_nonneg hR.le (dist_nonneg (x:=x) (y:=z))]

/-- The actual reflected term is a regular, uniform chord-Lipschitz
correction at any two fixed inner points. -/
theorem rootCapCorrection_diff {F : Type*} [NormedAddCommGroup F]
    {a R : ℝ} (ha : 0≤a) (hR : 0<R) (hR1 : R≤1)
    (p x z y : F) (hx : x∈ball p (R/4)) (hz : z∈ball p (R/4)) (hy : y∈closedBall p R) :
    |rootCapCorrectionSquare R p x y^(-a/2)-rootCapCorrectionSquare R p z y^(-a/2)|≤
      (a/2)*(R^2/16)^(-a/2-1)*(4*R*dist x z) := by
  have hL : 0<R^2/16 := by positivity
  have hxL:=rootCapCorrectionSquare_lower hR hR1 p x y hx hy
  have hzL:=rootCapCorrectionSquare_lower hR hR1 p z y hz hy
  have h:=rootRpow_negative_diff (a:=a/2) (by positivity) hL hxL hzL
  rw [show -(a/2)=-a/2 by ring] at h
  exact h.trans (mul_le_mul_of_nonneg_left (rootCapCorrectionSquare_diff hR hR1 p x z y hx hz hy) (by positivity))

end YauGap.Sampling
