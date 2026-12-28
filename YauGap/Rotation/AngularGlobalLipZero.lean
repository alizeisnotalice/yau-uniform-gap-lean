module
public import YauGap.Rotation.AngularGlobalLipSchur
public import YauGap.Rotation.IncrementGroupedPhysicalMass

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real Function YauGap.Geometry YauGap.Hodge YauGap.Sampling YauGap.Limit
open scoped Topology ContDiff InnerProductSpace ENNReal Classical
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
set_option maxHeartbeats 2000000

/-- Actual scalar zero-order compact pairing on the physical supported
charge, using the genuine order-one local Green kernel. -/
theorem angularGlobal_lip_zero_pair {M P:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c weight t D κ:ℝ}{k:ℝ→ℝ}(hc:0<c)(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hκ:0≤κ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {G:V→ℝ}(hG:ContinuousOn G M)(hGm:Measurable G)(hP:MeasurableSet P)
    (hSupport:∀ᵐ y∂surfaceMeasure M,y∉P→G y=0)
    (hRow:∀ x s,0<s→s≤t→((ENNReal.ofReal c•surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    let μ:=ENNReal.ofReal c•surfaceMeasure M
    |∫x,G x*(c*wedgeActualPotential M weight t k G x)∂μ|≤
      2*(2:ℝ)^(n-1)*D*κ*t*(∫x,‖G x‖^2∂μ):=by
  dsimp only
  let μ:Measure V:=ENNReal.ofReal c•surfaceMeasure M
  let ν:=μ.restrict P
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  letI:IsFiniteMeasure μ:=Measure.smul_finite _ ENNReal.ofReal_ne_top
  let U(x:V):ℝ:=∫y,wedgeActualGreen weight t k x y*G y∂ν
  let A(y:V):ℝ≥0∞:=ENNReal.ofReal ‖G y‖
  let K:=rootWedgeMetricTruncated (X:=V) (n-1) t
  have hAm:Measurable A:=hGm.norm.ennreal_ofReal
  have hMμ:∀ᵐ x∂μ,x∈M:=Measure.ae_smul_measure (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet) _
  have hMν:∀ᵐ x∂ν,x∈M:=ae_restrict_of_ae hMμ
  have hSupp:∀ᵐ y∂μ,y∉P→G y=0:=Measure.ae_smul_measure hSupport _
  have hUm:Measurable U:=((profileGreen_measurable hw ht htπ hI).mul (hGm.comp measurable_snd)).stronglyMeasurable.integral_prod_right' (ν:=ν) |>.measurable
  have hGi:Integrable (fun y=>‖G y‖^2) μ:=(surface_integrable_of_continuousOn hM (hG.norm.pow 2)).smul_measure ENNReal.ofReal_ne_top
  have hDom:∀ᵐ x∂ν,∀ᵐ y∂ν,ENNReal.ofReal ‖wedgeActualGreen weight t k x y*G y‖≤ENNReal.ofReal D*K x y*A y:=by
    filter_upwards [hMν] with x hx
    have hne:∀ᵐ y∂ν,y≠x:=ae_restrict_of_ae (Measure.ae_smul_measure (by
      rw [ae_iff];simpa using Absorption.surfaceMeasure_singleton (by omega :0<n) M x) _)
    filter_upwards [hMν,hne] with y hy hxy
    have hh:=surfaceDivergence_kernel_metric_bound hM hn hD hK (hM.2.2.1 x hx) hy hxy.symm
    have hf:K x y≠⊤:=by unfold K rootWedgeMetricTruncated;split_ifs <;> simp
    rw [norm_mul,Real.norm_eq_abs (wedgeActualGreen weight t k x y)]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hh (norm_nonneg _))).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hD,ENNReal.ofReal_toReal hf]
  have hB:=angularScale_compact_order_operator n hn ν ht hκ hD hRow A hAm
    (fun x y=>wedgeActualGreen weight t k x y*G y) hDom
  change (∫⁻x,ENNReal.ofReal (‖U x‖^2)∂ν)≤_ at hB
  simp_rw [A,←ENNReal.ofReal_pow (norm_nonneg _)] at hB
  rw [←ofReal_integral_eq_lintegral_ofReal hGi.restrict (ae_of_all _ fun _=>sq_nonneg _),
    ←ENNReal.ofReal_mul (by positivity)] at hB
  have hUi:Integrable (fun x=>‖U x‖^2) ν:=by
    refine ⟨(hUm.norm.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [show ∀a:ℝ,‖a^2‖=a^2 from fun a=>Real.norm_of_nonneg (sq_nonneg a)]
    exact hB.trans_lt ENNReal.ofReal_lt_top
  rw [←ofReal_integral_eq_lintegral_ofReal hUi (ae_of_all _ fun _=>sq_nonneg _)] at hB
  have hUb: (∫x,‖U x‖^2∂ν)≤(D*(2*(2:ℝ)^(n-1)*κ*t))^2*(∫x,‖G x‖^2∂ν):=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hB
  have hG2:MemLp G 2 ν:=(memLp_two_iff_integrable_sq_norm hGm.aestronglyMeasurable).mpr hGi.restrict
  have hU2:MemLp U 2 ν:=(memLp_two_iff_integrable_sq_norm hUm.aestronglyMeasurable).mpr hUi
  have hCauchy:=increment_integral_mul_Cauchy hG2 hU2
  simp only [Real.norm_eq_abs,sq_abs] at hCauchy
  have hEq(x:V):c*wedgeActualPotential M weight t k G x=U x:=by
    unfold U wedgeActualPotential
    rw [←setIntegral_eq_integral_of_ae_compl_eq_zero (μ:=surfaceMeasure M) (s:=P)]
    · dsimp only [ν,μ]
      rw [Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal hc.le,smul_eq_mul]
      apply congrArg (fun v:ℝ=>c*v)
      apply integral_congr_ae
      exact ae_of_all _ fun y=>by
        change G y*radialCompactGreen n weight t k (Real.arccos ⟪y,x⟫_ℝ)=
          radialCompactGreen n weight t k (Real.arccos ⟪x,y⟫_ℝ)*G y
        rw [real_inner_comm y x,mul_comm]
    · filter_upwards [hSupport] with y hy hyP
      simp [hy hyP]
  simp_rw [hEq]
  rw [←setIntegral_eq_integral_of_ae_compl_eq_zero (μ:=μ) (s:=P)]
  · have hUb':Real.sqrt (∫x,U x^2∂ν)≤D*(2*(2:ℝ)^(n-1)*κ*t)*Real.sqrt (∫x,G x^2∂ν):=by
      simp only [Real.norm_eq_abs,sq_abs] at hUb
      refine (Real.sqrt_le_sqrt hUb).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
    have hGpart:(∫x,G x^2∂ν)≤∫x,G x^2∂μ:=by
      simpa only [Real.norm_eq_abs,sq_abs] using setIntegral_le_integral hGi (ae_of_all _ fun _=>sq_nonneg _)
    calc
      _≤Real.sqrt (∫x,G x^2∂ν)*Real.sqrt (∫x,U x^2∂ν):=hCauchy
      _≤Real.sqrt (∫x,G x^2∂ν)*(D*(2*(2:ℝ)^(n-1)*κ*t)*Real.sqrt (∫x,G x^2∂ν)):=mul_le_mul_of_nonneg_left hUb' (Real.sqrt_nonneg _)
      _=D*(2*(2:ℝ)^(n-1)*κ*t)*(∫x,G x^2∂ν):=by
        rw [←mul_assoc,mul_comm (Real.sqrt _),mul_assoc,Real.mul_self_sqrt (integral_nonneg fun _=>sq_nonneg _)]
      _≤_:=by
        simp only [Real.norm_eq_abs,sq_abs]
        convert mul_le_mul_of_nonneg_left hGpart (show 0≤D*(2*(2:ℝ)^(n-1)*κ*t) by positivity) using 1 <;> ring
  · filter_upwards [hSupp] with x hx hxP
    rw [hx hxP,zero_mul]

end YauGap.Rotation
