module
public import YauGap.Rotation.AngularScaleGeometryNormalBound
public import YauGap.Sampling.LocalPositiveHolder

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace
namespace YauGap.Rotation
open Geometry Hodge Sampling

variable {X:Type*}[MeasurableSpace X]

theorem angularScale_dual_cauchy_sq (η:Measure X)(f g:X→ℝ≥0∞)
    (hf:Measurable f)(hg:Measurable g):
    (∫⁻ x,f x*g x∂η)^2≤(∫⁻ x,f x^2∂η)*(∫⁻ x,g x^2∂η):=by
  have h:=local_weighted_holder_two η (a:=1/2) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
    (fun x=>f x^2) (fun x=>g x^2) (hf.pow_const 2).aemeasurable (hg.pow_const 2).aemeasurable
  have hSQ(v:ℝ≥0∞):(v^2)^(1/2:ℝ)=v:=by
    rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show ((2:ℕ):ℝ)*(1/2:ℝ)=1 by norm_num,ENNReal.rpow_one]
  simp_rw [hSQ] at h
  exact (pow_le_pow_left₀ zero_le h 2).trans_eq (by
    rw [mul_pow,←ENNReal.rpow_natCast,←ENNReal.rpow_natCast,←ENNReal.rpow_mul,←ENNReal.rpow_mul,
      show (1/2:ℝ)*((2:ℕ):ℝ)=1 by norm_num,ENNReal.rpow_one,ENNReal.rpow_one])

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

/-- Pair the genuine differentiated normal integral against an actual
test field satisfying |test| ≤ sqrt(A) e on the physical surface.
Weighted Cauchy--Schwarz uses A once, exactly as in the source. This
is a squared bound on the actual signed cross pairing. -/
theorem angularScale_normal_dual_sq {M:Set V}(hM:Hypersurface M)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {weight t C:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)(hC:0≤C)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hDer:∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤C*edgeWeight n (l/t)/l^n)
    (m:Measure S)[SFinite m](hm:∀ᵐ y:S∂m,(y:V)∈M)
    (A e:S→ℝ)(hA:Measurable A)(he:Measurable e)(hAb:∀x,0≤A x∧A x≤1)(he0:∀x,0≤e x)
    (F:S→V)(hF:∀ᵐ y∂m,‖F y‖≤Real.sqrt (A y)*e y):
    let η:=angularScaleWeightedMeasure m A
    let P:=angularScaleProjectionPotential η (physicalSurfaceNormal M c) t
    (ENNReal.ofReal |∫ y,⟪F y,angularScaleNormalIntegral M c weight t k η y⟫_ℝ∂m|)^2≤
      ENNReal.ofReal (C^2)*(∫⁻ y,(P y)^2∂η)*(∫⁻ y,ENNReal.ofReal (e y)^2∂m) :=by
  let η:=angularScaleWeightedMeasure m A
  have hηle:η≤m:=angularScaleWeightedMeasure_le m A (fun x=>(hAb x).2)
  haveI:SFinite η:=by
    unfold η angularScaleWeightedMeasure
    infer_instance
  have hmη:∀ᵐ x:S∂η,(x:V)∈M:=ae_mono hηle hm
  let P:=angularScaleProjectionPotential η (physicalSurfaceNormal M c) t
  have hP:=angularScaleProjectionPotential_measurable η _ (physicalSurfaceNormal_measurable_unit hM hc).1 t
  let f(y:S):=ENNReal.ofReal (Real.sqrt (A y))*P y
  let g(y:S):=ENNReal.ofReal (e y)
  have hf:Measurable f:=(hA.sqrt.ennreal_ofReal).mul hP
  have hg:Measurable g:=he.ennreal_ofReal
  let Z(y:S):=⟪F y,angularScaleNormalIntegral M c weight t k η y⟫_ℝ
  have hPt:∀ᵐ y∂m,ENNReal.ofReal |Z y|≤ENNReal.ofReal C*(f y*g y):=by
    filter_upwards [hm,hF] with y hy hFy
    have hL:=angularScale_normalIntegral_point hM hc hw ht htπ hC hI hDer η hmη y hy
    have hI:=ENNReal.ofReal_le_ofReal (abs_real_inner_le_norm (F y) (angularScaleNormalIntegral M c weight t k η y))
    rw [ENNReal.ofReal_mul (norm_nonneg _)] at hI
    refine hI.trans ?_
    have hF':=ENNReal.ofReal_le_ofReal hFy
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at hF'
    exact (mul_le_mul' hF' hL).trans_eq (by dsimp [f,g];ring)
  have hCross:ENNReal.ofReal |∫y,Z y∂m|≤ENNReal.ofReal C*(∫⁻ y,f y*g y∂m):=by
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←Real.norm_eq_abs,ofReal_norm]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [hPt] with y hy
    rw [←ofReal_norm,Real.norm_eq_abs]
    exact hy
  have hEq:(∫⁻ y,f y^2∂m)=(∫⁻ y,P y^2∂η):=by
    unfold η angularScaleWeightedMeasure
    rw [lintegral_withDensity_eq_lintegral_mul _ hA.ennreal_ofReal (hP.pow_const 2)]
    apply lintegral_congr
    intro y
    dsimp [f]
    rw [mul_pow,←ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (hAb y).1]
  dsimp only
  change (ENNReal.ofReal |∫ y,Z y∂m|)^2≤_
  refine (pow_le_pow_left₀ zero_le hCross 2).trans ?_
  rw [mul_pow,←ENNReal.ofReal_pow hC]
  exact (mul_le_mul_right (angularScale_dual_cauchy_sq m f g hf hg) _).trans_eq (by simp only [hEq,g,P,η,mul_assoc])

end YauGap.Rotation
