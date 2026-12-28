module
public import YauGap.Rotation.AngularScaleGeometryNormalPoint

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace
namespace YauGap.Rotation
open Geometry Hodge

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

def angularScaleNormalIntegral (M:Set V)(c:YauGap.Separation.Round n→Bool)
    (weight t:ℝ)(k:ℝ→ℝ)(η:Measure S)(y:S):V:=
  ∫ x, surfaceKernelNormalLimit M c weight t k y.val x.val∂η

theorem angularScaleProjectionPotential_measurable (η:Measure S)[SFinite η](N:S→V)
    (hN:Measurable N)(t:ℝ):Measurable (angularScaleProjectionPotential η N t):=by
  have hD:Continuous (fun p:S×S=>sphericalRotationDistance p.1 p.2):=
    Real.continuous_arccos.comp ((continuous_subtypeVal.comp continuous_fst).inner (continuous_subtypeVal.comp continuous_snd))
  have hK:Measurable (fun p:S×S=>angularScaleGeoKernel n t p.1 p.2):=by
    simp_rw [angularScaleGeoKernel_eq]
    exact (measurable_const.div (hD.measurable.pow_const n)).ennreal_ofReal.ite
      ((measurableSet_lt measurable_const hD.measurable).inter (measurableSet_lt hD.measurable measurable_const)) measurable_const
  have hW:=angularScaleEdge_measurable n t
  have hΘ:=angularScaleSineSq_measurable N hN
  exact ((hK.mul hW).mul (ENNReal.continuous_rpow_const.measurable.comp hΘ)).lintegral_prod_right'

/-- Literal Bochner integral of the true differentiated normal part. The
positive dominating integral is the same one in the verified shell
bound. This remains valid without any regularity assumption on A. -/
theorem angularScale_normalIntegral_point {M:Set V}(hM:Hypersurface M)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {weight t C:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)(hC:0≤C)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hDer:∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤C*edgeWeight n (l/t)/l^n)
    (η:Measure S)(hη:∀ᵐ x:S∂η,(x:V)∈M)(y:S)(hy:(y:V)∈M):
    ENNReal.ofReal ‖angularScaleNormalIntegral M c weight t k η y‖≤
      ENNReal.ofReal C*angularScaleProjectionPotential η (physicalSurfaceNormal M c) t y :=by
  unfold angularScaleNormalIntegral angularScaleProjectionPotential
  rw [ofReal_norm,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [hη] with x hx
  rw [←ofReal_norm]
  have h:=angularScale_normal_kernel_point hM hc hw ht htπ hC hI hDer y x hy hx
  simpa only [mul_assoc] using h

theorem angularScale_normalIntegral_sq {M:Set V}(hM:Hypersurface M)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {weight t C:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)(hC:0≤C)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hDer:∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤C*edgeWeight n (l/t)/l^n)
    (η:Measure S)[SFinite η](hη:∀ᵐ x:S∂η,(x:V)∈M):
    (∫⁻ y,(ENNReal.ofReal ‖angularScaleNormalIntegral M c weight t k η y‖)^2∂η)≤
      ENNReal.ofReal (C^2)*(∫⁻ y,(angularScaleProjectionPotential η (physicalSurfaceNormal M c) t y)^2∂η) :=by
  have hN:Measurable (physicalSurfaceNormal M c):=(physicalSurfaceNormal_measurable_unit hM hc).1
  have hP:=angularScaleProjectionPotential_measurable η _ hN t
  rw [ENNReal.ofReal_pow hC,←lintegral_const_mul _ (hP.pow_const 2)]
  apply lintegral_mono_ae
  filter_upwards [hη] with y hy
  rw [←mul_pow]
  exact pow_le_pow_left₀ zero_le (angularScale_normalIntegral_point hM hc hw ht htπ hC hI hDer η hη y hy) 2

end YauGap.Rotation
