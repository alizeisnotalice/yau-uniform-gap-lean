module
public import YauGap.Rotation.ProjectorTranslation
public import YauGap.Rotation.ExponentialPoissonScalarDistribution
public import YauGap.Rotation.ExponentialGeometry

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure NormedSpace YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace Interval ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
set_option maxHeartbeats 1000000

theorem increment_scalar_curve_point {f:V→ℝ}(hf:ContDiff ℝ ∞ f)
    {γ:ℝ→V}{v:ℝ→V}(hγ:∀s,HasDerivAt γ (v s) s)(hv:Continuous v)
    {R:ℝ}(hR:0≤R)(hB:∀s,‖v s‖≤R)(hTan:∀s,⟪γ s,v s⟫_ℝ=0):
    let m:=volume.restrict (Ioc (0:ℝ) 1)
    ‖f (γ 1)-f (γ 0)‖^2≤R^2*(∫s,‖roundGradient f (γ s)‖^2∂m):=by
  dsimp only
  let m:Measure ℝ:=volume.restrict (Ioc 0 1)
  letI:IsProbabilityMeasure m:=⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,
    Real.volume_Ioc,sub_zero,ENNReal.ofReal_one]⟩
  let D(s:ℝ):V:=roundGradient f (γ s)
  have hF(s:ℝ):HasDerivAt (fun a:ℝ=>f (γ a)) ⟪D s,v s⟫_ℝ s:=by
    have he:=((hf.differentiable (by simp) (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s))
    have heq:⟪D s,v s⟫_ℝ=fderiv ℝ f (γ s) (v s):=inner_roundGradient_of_tangent f (hTan s)
    rw [heq]
    exact he
  have hG:Continuous (roundGradient f):=
    (contDiff_iff_contDiffAt.mpr (fun q=>contDiffAt_sphereProjectedGradient_of_contDiffAt hf.contDiffAt) :
      ContDiff ℝ ∞ (roundGradient f)).continuous
  have hDx:Continuous D:=hG.comp (continuous_iff_continuousAt.mpr fun s=>(hγ s).continuousAt)
  have hJ:Continuous (fun s:ℝ=>⟪D s,v s⟫_ℝ):=hDx.inner hv
  have hFTC:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>hF s) (hJ.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le (show (0:ℝ)≤1 by norm_num)] at hFTC
  have hDA:MemLp D 2 m:=(memLp_two_iff_integrable_sq_norm hDx.aestronglyMeasurable).mpr
    (((hDx.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
  have hCS:=integral_norm_le_sqrt_measure_mul_sqrt_energy (m:=m) hDA
  have hL1:(∫s,‖D s‖∂m)≤Real.sqrt (∫s,‖D s‖^2∂m):=by
    simpa only [measure_univ,ENNReal.toReal_one,Real.sqrt_one,one_mul] using hCS
  have hJi:Integrable (fun s=>‖⟪D s,v s⟫_ℝ‖) m:=
    ((hJ.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
  have hE:‖f (γ 1)-f (γ 0)‖≤R*Real.sqrt (∫s,‖D s‖^2∂m):=by
    calc
      _≤∫s,‖⟪D s,v s⟫_ℝ‖∂m:=by rw [←hFTC];exact norm_integral_le_integral_norm _
      _≤∫s,R*‖D s‖∂m:=integral_mono hJi ((hDA.integrable (by norm_num)).norm.const_mul _) fun s=>by
        change ‖⟪D s,v s⟫_ℝ‖≤R*‖D s‖
        rw [Real.norm_eq_abs,mul_comm]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hB s) (norm_nonneg _))
      _=R*(∫s,‖D s‖∂m):=integral_const_mul _ _
      _≤_:=mul_le_mul_of_nonneg_left hL1 hR
  have h:=pow_le_pow_left₀ (norm_nonneg _) hE 2
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _)] at h
  exact h

end YauGap.Rotation
