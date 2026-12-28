module
public import YauGap.Rotation.ProfileTangentialDualTest
public import YauGap.Rotation.ProjectorVariableActualC1Dual

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling YauGap.Harmonic
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

def profileBallKernel (t:ℝ)(y x:V):ℝ≥0∞:=if dist x y<t then 1 else 0

theorem profileBallKernel_measurable (t:ℝ):Measurable (Function.uncurry (profileBallKernel (n:=n) t)):=by
  unfold profileBallKernel Function.uncurry
  exact measurable_const.ite (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const) measurable_const

theorem profileBallKernel_integral (μ:Measure V)(t:ℝ)(y:V):
    (∫⁻ x,profileBallKernel t y x∂μ)=μ (ball y t):=by
  have hEq:(fun x=>profileBallKernel t y x)=(ball y t).indicator (fun _=>1):=by
    funext x
    by_cases h:dist x y<t
    · simp [profileBallKernel,h,indicator_of_mem (mem_ball.mpr h)]
    · simp [profileBallKernel,h,indicator_of_notMem (fun hIn=>h (mem_ball.mp hIn))]
  rw [hEq,lintegral_indicator measurableSet_ball,lintegral_const,one_mul,Measure.restrict_apply_univ]

theorem profileFarLocalMass_lintegral {M P:Set V}(hM:Hypersurface M)
    {Z:V→V}(hZ:ContDiff ℝ 1 Z)(t:ℝ)(y:V):
    ENNReal.ofReal (profileFarLocalMass M P t Z y)=
      ∫⁻ x,profileBallKernel t y x*ENNReal.ofReal ‖Z x‖∂(surfaceMeasure M).restrict P:=by
  let μ:= (surfaceMeasure M).restrict P
  have hZint:Integrable (fun x=>‖Z x‖) μ:=
    (surface_integrable_of_continuousOn hM hZ.continuous.norm.continuousOn).restrict
  change ENNReal.ofReal (∫ x in ball y t,‖Z x‖∂μ)=_
  rw [ofReal_integral_eq_lintegral_ofReal hZint.restrict (ae_of_all _ fun _=>norm_nonneg _),
    ←lintegral_indicator measurableSet_ball]
  apply lintegral_congr
  intro x
  by_cases h:dist x y<t
  · simp [profileBallKernel,h,indicator_of_mem (mem_ball.mpr h)]
  · simp [profileBallKernel,h,indicator_of_notMem (fun hIn=>h (mem_ball.mp hIn))]

/-- Literal physical surface-to-spherical-volume local mass Schur bound
with the two actual dimensional endpoint masses. -/
theorem profileFarLocalMass_schur {M P:Set V}(hM:Hypersurface M)
    {t κ C:ℝ}(ht:0<t)(hκ:0≤κ)(hC:0≤C)
    {Z:V→V}(hZ:ContDiff ℝ 1 Z)
    (hRow:∀ y,((surfaceMeasure M).restrict P) (ball y t)≤ENNReal.ofReal (κ*t^n))
    (hCol:∀ x,sphereVolume n (ball x t)≤ENNReal.ofReal (C*t^(n+1))):
    (∫⁻ y,(ENNReal.ofReal (profileFarLocalMass M P t Z y))^2∂sphereVolume n)≤
      ENNReal.ofReal (κ*C*t^(2*n+1))*(∫⁻ x,ENNReal.ofReal ‖Z x‖^2∂(surfaceMeasure M).restrict P):=by
  let μ:Measure V:=(surfaceMeasure M).restrict P
  let ν:=sphereVolume n
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  letI:IsFiniteMeasure ν:=finite_sphereVolume n
  let A (x:V):ℝ≥0∞:=ENNReal.ofReal ‖Z x‖
  have hA:Measurable A:=hZ.continuous.norm.measurable.ennreal_ofReal
  have hRo(y:V):(∫⁻ x,profileBallKernel t y x∂μ)≤ENNReal.ofReal (κ*t^n):=by
    rw [profileBallKernel_integral];exact hRow y
  have hCo(x:V):(∫⁻ y,profileBallKernel t y x∂ν)≤ENNReal.ofReal (C*t^(n+1)):=by
    simp_rw [show ∀ y:V,profileBallKernel t y x=profileBallKernel t x y from fun y=>by simp [profileBallKernel,dist_comm x y]]
    rw [profileBallKernel_integral];exact hCol x
  simp_rw [profileFarLocalMass_lintegral hM hZ t]
  change (∫⁻ y,(∫⁻ x,profileBallKernel t y x*A x∂μ)^2∂ν)≤_
  refine (root_wedge_schur_sq μ ν _ (profileBallKernel_measurable t) A hA _ _ hRo hCo).trans_eq ?_
  dsimp only [A]
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1; congr 1
  rw [pow_succ,show 2*n=n+n by omega,pow_add]
  ring

/-- Actual C¹ jet bound from the true tangent directional derivative
estimate, rather than the much larger full raw inner-product derivative. -/
theorem profileFarDualTest_jet_pointwise {M P:Set V}(hM:Hypersurface M)(hP:MeasurableSet P)
    {weight t δ D E B:ℝ}{k:ℝ→ℝ}(hn:2≤n)
    (hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hδ:0<δ)(hδ1:δ≤1)
    (hD:0≤D)(hE:0≤E)(hB:0≤B)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀ l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    (hDer:∀ s,|deriv Real.smoothTransition s|≤B)
    {Z:V→V}(hZ:ContDiff ℝ 1 Z){y:V}(hy:‖y‖=1):
    let A:=3*D/δ^(n-1)
    let C:=(3*(2*B*D+E)+4*D)/δ^n
    let Y:=profileFarDualTest M P weight t δ k Z
    let m:=profileFarLocalMass M P t Z y
    ‖radialTangentField Y y‖^2≤4*A^2*m^2 ∧
      covariantEnergy Y y≤(n+2:ℝ)^2*(4*C+2*A)^2*m^2:=by
  dsimp only
  let Y:=profileFarDualTest M P weight t δ k Z
  let m:=profileFarLocalMass M P t Z y
  let A:=3*D/δ^(n-1)
  let C:=(3*(2*B*D+E)+4*D)/δ^n
  have hm:0≤m:=profileFarLocalMass_nonneg M P t Z y
  have hY:=profileFarDualTest_C1 hM hP hw ht htπ hδ hI hZ
  have hV:‖Y y‖≤A*m:=(profileFarDualTest_pointwise hM hP hn hw ht htπ hδ hδ1 hD hE hB hI hK hKd hDer hZ hy 0 (by simp)).1
  let Q:=sphereTangentProjection y
  have hP'(v:V):‖Q v‖≤2*‖v‖:=by
    have he:sphereTangentProjection y v=roundProjection y v:=by
      change v-⟪y,v⟫_ℝ•y=v-⟪v,y⟫_ℝ•y
      rw [real_inner_comm y v]
    change ‖sphereTangentProjection y v‖≤_
    rw [he]
    exact projectorVariable_roundProjection_norm hy v
  have hVal:‖radialTangentField Y y‖≤2*A*m:=by
    rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one hy]
    exact (projectorVariable_roundProjection_norm hy _).trans (by linarith [hV])
  have hCov(v:V):‖covariantDerivative Y y v‖≤(4*C+2*A)*m*‖v‖:=by
    rw [projectorVariable_C1_covariant_formula hy (hY.differentiable_one y)]
    change ‖Q (fderiv ℝ Y y (Q v))-⟪Y y,y⟫_ℝ•Q v‖≤_
    have hQt:⟪y,Q v⟫_ℝ=0:=by
      unfold Q;rw [sphereTangentProjection_apply,inner_sub_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,hy,one_pow,mul_one,sub_self]
    have hDy:‖fderiv ℝ Y y (Q v)‖≤C*‖Q v‖*m:=(profileFarDualTest_pointwise hM hP hn hw ht htπ hδ hδ1 hD hE hB hI hK hKd hDer hZ hy (Q v) hQt).2
    have hI':|⟪Y y,y⟫_ℝ|≤‖Y y‖:=by simpa [hy] using abs_real_inner_le_norm (Y y) y
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _≤2*‖fderiv ℝ Y y (Q v)‖+(A*m)*(2*‖v‖):=
        add_le_add (hP' _) (mul_le_mul (hI'.trans hV) (hP' _) (norm_nonneg _) (by positivity))
      _≤2*(C*(2*‖v‖)*m)+(A*m)*(2*‖v‖):=add_le_add_left
        (mul_le_mul_of_nonneg_left (hDy.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hP' _) (by dsimp[C];positivity)) hm)) (by norm_num)) _
      _=_:=by ring
  constructor
  · exact (pow_le_pow_left₀ (norm_nonneg _) hVal 2).trans_eq (by ring)
  · unfold covariantEnergy tensorNormSquared
    calc
      _≤∑ _i:Fin (n+2),∑ _j:Fin (n+2),((4*C+2*A)*m)^2:=by
        apply Finset.sum_le_sum;intro i _
        apply Finset.sum_le_sum;intro j _
        rw [←sq_abs]
        apply pow_le_pow_left₀ (abs_nonneg _)
        have hI':=abs_real_inner_le_norm (coordinateVector i) (covariantDerivative Y y (coordinateVector j))
        have hi:‖coordinateVector i‖=1:=(EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one i
        have hj:‖coordinateVector j‖=1:=(EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one j
        rw [hi,one_mul] at hI'
        exact hI'.trans (by simpa only [hj,mul_one] using hCov (coordinateVector j))
      _=_:=by simp;ring

end YauGap.Rotation
