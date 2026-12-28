module
public import YauGap.Rotation.ProfileTangentialDualLeading
public import YauGap.Rotation.AngularScaleGeometryCompactTraceSchur

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real Function YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal Classical
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
set_option maxHeartbeats 2000000

theorem profileFullPrimalScaled_measurable_bounded {M P:Set V}(hM:Hypersurface M)
    {c weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {W:V→V}(hW:Measurable W):
    Measurable (profileFullPrimalScaled M P c weight t k W):=by
  let μ:Measure V:=(ENNReal.ofReal c•surfaceMeasure M).restrict P
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hT:Measurable (fun p:V×V=>profileTangentialTransport p.1 p.2 (W p.2)):=by
    unfold profileTangentialTransport
    exact (hW.comp measurable_snd).sub
      (((measurable_fst.inner (hW.comp measurable_snd)).div
        (wedgeTransportDenom_smooth.continuous.measurable.comp (measurable_fst.inner measurable_snd))).smul
        (measurable_fst.add measurable_snd))
  have hF:Measurable (fun p:V×V=>wedgeActualGreen weight t k p.1 p.2 • profileTangentialTransport p.1 p.2 (W p.2)):=
    (profileGreen_measurable hw ht htπ hI).smul hT
  exact hF.stronglyMeasurable.integral_prod_right' (ν:=μ) |>.measurable

/-- Actual full physical Schur bound for a genuine bounded measurable
vector source. No continuity of the intrinsic derivative of a Lip
cutoff is required; the two independent restrictions are retained. -/
theorem profileFullPrimalScaled_schur_bounded {M P Q:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c weight t D κ C:ℝ}{k:ℝ→ℝ}(hc:0<c)(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hκ:0≤κ)(hC:0≤C)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {W:V→V}(hW:Measurable W)(hWbd:∃B:ℝ,0≤B∧∀ᵐ y∂surfaceMeasure M,‖W y‖≤B)
    (hRow:∀ x s,0<s→s≤2*t→((ENNReal.ofReal c•surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n))
    (hCol:∀ y s,0<s→s≤2*t→((ENNReal.ofReal c•surfaceMeasure M).restrict Q) (ball y s)≤ENNReal.ofReal (C*s^n)):
    Integrable (fun x=>‖profileFullPrimalScaled M P c weight t k W x‖^2) ((ENNReal.ofReal c•surfaceMeasure M).restrict Q) ∧
    (∫ x,‖profileFullPrimalScaled M P c weight t k W x‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict Q)≤
      ((3*D)^2*(4*(2:ℝ)^(n-1)*t)^2*κ*C)*(∫ y,‖W y‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict P):=by
  let μ:Measure V:=(ENNReal.ofReal c•surfaceMeasure M).restrict P
  let ν:Measure V:=(ENNReal.ofReal c•surfaceMeasure M).restrict Q
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  letI:IsFiniteMeasure (ENNReal.ofReal c•surfaceMeasure M):=Measure.smul_finite _ ENNReal.ofReal_ne_top
  letI:IsFiniteMeasure μ:=inferInstanceAs (IsFiniteMeasure ((ENNReal.ofReal c•surfaceMeasure M).restrict P))
  letI:IsFiniteMeasure ν:=inferInstanceAs (IsFiniteMeasure ((ENNReal.ofReal c•surfaceMeasure M).restrict Q))
  let d:=n-1
  let K:=rootWedgeMetricTruncated (X:=V) d (2*t)
  let A(y:V):ℝ≥0∞:=ENNReal.ofReal ‖W y‖
  let E:=ENNReal.ofReal (3*D)
  have hAm:Measurable A:=hW.norm.ennreal_ofReal
  have hKm:Measurable (uncurry K):=angularScale_compact_order_measurable n (2*t)
  have hRow'(x:V):(∫⁻ y,K x y∂μ)≤ENNReal.ofReal (4*(2:ℝ)^d*κ*t):=by
    have hh:=surface_divergence_order_row μ d (by positivity:0<2*t) hκ x (fun s hs hst=>by
      have he:d+1=n:=by dsimp[d];omega
      simpa only [he] using hRow x s hs hst)
    convert hh using 1 <;> ring
  have hCol'(y:V):(∫⁻ x,K x y∂ν)≤ENNReal.ofReal (4*(2:ℝ)^d*C*t):=by
    have hh:=surface_divergence_order_row ν d (by positivity:0<2*t) hC y (fun s hs hst=>by
      have he:d+1=n:=by dsimp[d];omega
      simpa only [he] using hCol y s hs hst)
    have he:(∫⁻ x,K x y∂ν)=∫⁻ x,K y x∂ν:=by congr 1;ext x;simp [K,rootWedgeMetricTruncated,dist_comm]
    rw [he]
    convert hh using 1 <;> ring
  have hMμ:∀ᵐ y∂μ,y∈M:=ae_restrict_of_ae (Measure.ae_smul_measure
    (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet) _)
  have hMν:∀ᵐ x∂ν,x∈M:=ae_restrict_of_ae (Measure.ae_smul_measure
    (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet) _)
  have hp(x:V)(hx:x∈M):
      ENNReal.ofReal ‖profileFullPrimalScaled M P c weight t k W x‖≤ E*(∫⁻ y,K x y*A y∂μ):=by
    rw [profileFullPrimalScaled_near_at_radius hM ht htπ W (hM.2.2.1 x hx)]
    unfold profileNearPrimalScaled
    rw [ofReal_norm,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
    have hne:∀ᵐ y∂μ,y≠x:=ae_restrict_of_ae (Measure.ae_smul_measure (by
      rw [ae_iff];simpa using Absorption.surfaceMeasure_singleton (by omega:0<n) M x) _)
    filter_upwards [hMμ,hne] with y hy hxy
    rw [←ofReal_norm]
    have hh:=profileNearPrimal_pointwise_kernel_bound hM hn htπ ht hD hK (hM.2.2.1 x hx) hy hxy.symm (W y)
    refine (ENNReal.ofReal_le_ofReal hh).trans_eq ?_
    have hfin:K x y≠⊤:=by unfold K rootWedgeMetricTruncated;split_ifs <;> simp
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hfin]
    simp only [E,A,K,mul_assoc]
  have hMe:=profileFullPrimalScaled_measurable_bounded hM (P:=P) (c:=c) hw ht htπ hI hW
  have hWi:Integrable (fun y=>‖W y‖^2) μ:=by
    obtain ⟨B,hB,hbd⟩:=hWbd
    apply (integrable_const (B^2)).mono' (hW.norm.pow_const 2).aestronglyMeasurable
    filter_upwards [ae_restrict_of_ae (Measure.ae_smul_measure hbd (ENNReal.ofReal c)) (s:=P)] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hPB:∀ᵐ x∂ν,ENNReal.ofReal (‖profileFullPrimalScaled M P c weight t k W x‖^2)≤
      E^2*(∫⁻ y,K x y*A y∂μ)^2:=by
    filter_upwards [hMν] with x hx
    rw [ENNReal.ofReal_pow (norm_nonneg _),←mul_pow]
    exact pow_le_pow_left₀ zero_le (hp x hx) 2
  have hAct:Measurable (fun x=>∫⁻y,K x y*A y∂μ):=(hKm.mul (hAm.comp measurable_snd)).lintegral_prod_right'
  have hBound:(∫⁻x,ENNReal.ofReal (‖profileFullPrimalScaled M P c weight t k W x‖^2)∂ν)≤
      ENNReal.ofReal ((3*D)^2*(4*(2:ℝ)^(n-1)*t)^2*κ*C)*(∫⁻ y,ENNReal.ofReal (‖W y‖^2)∂μ):=by
    calc
      _≤∫⁻x,E^2*(∫⁻y,K x y*A y∂μ)^2∂ν:=lintegral_mono_ae hPB
      _=E^2*(∫⁻x,(∫⁻y,K x y*A y∂μ)^2∂ν):=lintegral_const_mul _ (hAct.pow_const 2)
      _≤E^2*(ENNReal.ofReal (4*(2:ℝ)^d*κ*t)*ENNReal.ofReal (4*(2:ℝ)^d*C*t)*(∫⁻ y,A y^2∂μ)):=
        mul_le_mul_right (root_wedge_schur_sq μ ν K hKm A hAm _ _ hRow' hCol') _
      _=_:=by
        simp_rw [A,←ENNReal.ofReal_pow (norm_nonneg _)]
        dsimp only [E,d]
        rw [←ENNReal.ofReal_pow (by positivity),←mul_assoc,←mul_assoc,
          ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
        congr 1;congr 1;ring
  rw [←ofReal_integral_eq_lintegral_ofReal hWi (ae_of_all _ fun _=>sq_nonneg _),←ENNReal.ofReal_mul (by positivity)] at hBound
  have hi:Integrable (fun x=>‖profileFullPrimalScaled M P c weight t k W x‖^2) ν:=by
    refine ⟨(hMe.norm.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [show ∀a:ℝ,‖a^2‖=a^2 from fun a=>by rw [Real.norm_of_nonneg (sq_nonneg a)]]
    exact hBound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _=>sq_nonneg _)] at hBound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hBound

end YauGap.Rotation
