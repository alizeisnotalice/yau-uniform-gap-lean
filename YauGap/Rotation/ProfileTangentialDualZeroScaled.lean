module
public import YauGap.Rotation.ProfileTangentialDualZeroSchur
public import YauGap.Rotation.ProjectedGradientDistanceMeasurable

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal Classical
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

def profileZeroPrimalScaled (M P:Set V)(c weight t:ℝ)(k:ℝ→ℝ)(W:V→ℝ)(x:V):V:=
  ∫ y,wedgeActualGreen weight t k x y•(W y•profileTangentialZero M x y)∂(ENNReal.ofReal c•surfaceMeasure M).restrict P

theorem profileZeroPrimalScaled_eq (M P:Set V){c:ℝ}(hc:0≤c)(weight t:ℝ)(k:ℝ→ℝ)(W:V→ℝ):
    profileZeroPrimalScaled M P c weight t k W=fun x=>c•profileZeroPrimal M P weight t k W x:=by
  funext x
  unfold profileZeroPrimalScaled profileZeroPrimal
  rw [Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal hc]

theorem profileZeroPrimalScaled_measurable {M P:Set V}(hM:Hypersurface M)
    {c weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {W:V→ℝ}(hW:ContinuousOn W M):
    Measurable (profileZeroPrimalScaled M P c weight t k W):=by
  let μ:Measure V:=(ENNReal.ofReal c•surfaceMeasure M).restrict P
  let W₀:=M.piecewise W 0
  have hW₀:Measurable W₀:=hW.measurable_piecewise continuousOn_const hM.1.measurableSet
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hZ:Measurable (fun p:V×V=>surfaceTangent M p.2 p.1):=
    (surfaceTangent_joint_measurable_projDist hM).comp (measurable_snd.prodMk measurable_fst)
  have hs:Measurable (fun p:V×V=>⟪p.1,p.2⟫_ℝ):=measurable_fst.inner measurable_snd
  have hd:Measurable (fun p:V×V=>wedgeTransportDenom ⟪p.1,p.2⟫_ℝ):=wedgeTransportDenom_smooth.continuous.measurable.comp hs
  have hA:Measurable (fun p:V×V=>profileTangentialZero M p.1 p.2):=by
    have h1:Measurable (fun p:V×V=>(n:ℝ)•p.2):=(measurable_const (a:=(n:ℝ))).smul measurable_snd
    have h2:Measurable (fun p:V×V=>((n:ℝ)*⟪p.1,p.2⟫_ℝ/wedgeTransportDenom ⟪p.1,p.2⟫_ℝ)•(p.1+p.2)):=
      ((measurable_const.mul hs).div hd).smul (measurable_fst.add measurable_snd)
    have h3:Measurable (fun p:V×V=>(1/wedgeTransportDenom ⟪p.1,p.2⟫_ℝ)•surfaceTangent M p.2 p.1):=
      (measurable_const.div hd).smul hZ
    have h4:Measurable (fun p:V×V=>(⟪p.1,surfaceTangent M p.2 p.1⟫_ℝ/wedgeTransportDenom ⟪p.1,p.2⟫_ℝ^2)•(p.1+p.2)):=
      ((measurable_fst.inner hZ).div (hd.pow_const 2)).smul (measurable_fst.add measurable_snd)
    exact ((h1.sub h2).add h3).sub h4
  have hF:Measurable (fun p:V×V=>wedgeActualGreen weight t k p.1 p.2 • (W₀ p.2•profileTangentialZero M p.1 p.2)):=
    (profileGreen_measurable hw ht htπ hI).smul ((hW₀.comp measurable_snd).smul hA)
  convert (hF.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable using 1
  funext x
  unfold profileZeroPrimalScaled
  apply integral_congr_ae
  have hMe:∀ᵐ y∂μ,y∈M:=ae_restrict_of_ae
    (Measure.ae_smul_measure (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet) _)
  filter_upwards [hMe] with y hy
  rw [show W₀ y=W y from piecewise_eq_of_mem _ _ _ hy]

theorem profileZeroPrimalScaled_schur {M P Q:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c weight t D κ C:ℝ}{k:ℝ→ℝ}(hc:0<c)(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hκ:0≤κ)(hC:0≤C)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {W:V→ℝ}(hW:ContinuousOn W M)
    (hRow:∀ x s,0<s→s≤t→((ENNReal.ofReal c•surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n))
    (hCol:∀ y s,0<s→s≤t→((ENNReal.ofReal c•surfaceMeasure M).restrict Q) (ball y s)≤ENNReal.ofReal (C*s^n)):
    (∫⁻ x,ENNReal.ofReal ‖profileZeroPrimalScaled M P c weight t k W x‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict Q)≤
      ENNReal.ofReal (((3*(n:ℝ)+3)*D)^2*(2*(2:ℝ)^(n-1)*t)^2*κ*C)*
      (∫⁻ y,ENNReal.ofReal ‖W y‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict P):=by
  have hR₀(x:V)(s:ℝ)(hs:0<s)(hst:s≤t):
      ((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal ((κ/c)*s^n):=by
    have hh:=hRow x s hs hst
    rw [Measure.restrict_smul,Measure.smul_apply] at hh
    have he:ENNReal.ofReal c*ENNReal.ofReal ((κ/c)*s^n)=ENNReal.ofReal (κ*s^n):=by
      rw [←ENNReal.ofReal_mul hc.le];congr 1;field_simp [hc.ne'] <;> ring
    rw [←he] at hh
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp hh
  have hC₀(y:V)(s:ℝ)(hs:0<s)(hst:s≤t):
      ((surfaceMeasure M).restrict Q) (ball y s)≤ENNReal.ofReal ((C/c)*s^n):=by
    have hh:=hCol y s hs hst
    rw [Measure.restrict_smul,Measure.smul_apply] at hh
    have he:ENNReal.ofReal c*ENNReal.ofReal ((C/c)*s^n)=ENNReal.ofReal (C*s^n):=by
      rw [←ENNReal.ofReal_mul hc.le];congr 1;field_simp [hc.ne'] <;> ring
    rw [←he] at hh
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp hh
  have h:=profileZeroPrimal_schur hM hn hw ht htπ hD (div_nonneg hκ hc.le) (div_nonneg hC hc.le) hI hK hW hR₀ hC₀
  rw [profileZeroPrimalScaled_eq M P hc.le]
  simp_rw [norm_smul,Real.norm_eq_abs c,abs_of_nonneg hc.le,ENNReal.ofReal_mul hc.le,mul_pow]
  rw [Measure.restrict_smul,Measure.restrict_smul,lintegral_smul_measure,lintegral_smul_measure,
    lintegral_const_mul' _ _ (by simp),smul_eq_mul,smul_eq_mul,←mul_assoc]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [←mul_assoc,←mul_assoc,←ENNReal.ofReal_pow hc.le,←ENNReal.ofReal_mul hc.le,
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  congr 1;congr 1
  field_simp [hc.ne'] <;> ring



theorem profileZeroPrimalScaled_schur_real {M P Q:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c weight t D κ C:ℝ}{k:ℝ→ℝ}(hc:0<c)(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hκ:0≤κ)(hC:0≤C)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {W:V→ℝ}(hW:ContinuousOn W M)
    (hRow:∀ x s,0<s→s≤t→((ENNReal.ofReal c•surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n))
    (hCol:∀ y s,0<s→s≤t→((ENNReal.ofReal c•surfaceMeasure M).restrict Q) (ball y s)≤ENNReal.ofReal (C*s^n)):
    Integrable (fun x=>‖profileZeroPrimalScaled M P c weight t k W x‖^2) ((ENNReal.ofReal c•surfaceMeasure M).restrict Q) ∧
    (∫ x,‖profileZeroPrimalScaled M P c weight t k W x‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict Q)≤
      (((3*(n:ℝ)+3)*D)^2*(2*(2:ℝ)^(n-1)*t)^2*κ*C)*(∫ y,‖W y‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict P):=by
  have hh:=profileZeroPrimalScaled_schur hM hn hc hw ht htπ hD hκ hC hI hK hW hRow hCol
  have hWi:Integrable (fun y=>‖W y‖^2) ((ENNReal.ofReal c•surfaceMeasure M).restrict P):=
    ((surface_integrable_of_continuousOn hM (hW.norm.pow 2)).smul_measure ENNReal.ofReal_ne_top).restrict
  simp_rw [←ENNReal.ofReal_pow (norm_nonneg _)] at hh
  rw [←ofReal_integral_eq_lintegral_ofReal hWi (ae_of_all _ fun _=>sq_nonneg _),←ENNReal.ofReal_mul (by positivity)] at hh
  have hMe:=profileZeroPrimalScaled_measurable hM (P:=P) (c:=c) hw ht htπ hI hW
  have hi:Integrable (fun x=>‖profileZeroPrimalScaled M P c weight t k W x‖^2) ((ENNReal.ofReal c•surfaceMeasure M).restrict Q):=by
    refine ⟨(hMe.norm.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [show ∀a:ℝ, ‖a^2‖=a^2 from fun a=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg a)]]
    exact hh.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _=>sq_nonneg _)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
end YauGap.Rotation
