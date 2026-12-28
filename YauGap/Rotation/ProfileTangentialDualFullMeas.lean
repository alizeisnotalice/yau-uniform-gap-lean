module
public import YauGap.Rotation.ProfileTangentialDualFull

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal Classical
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem profileGreen_measurable {weight t:ℝ}{k:ℝ→ℝ}
    (hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t)):
    Measurable (Function.uncurry (wedgeActualGreen (n:=n) weight t k)):=by
  have hC:ContinuousOn (wedgeAngleScalar n weight t k) (Iio 1):=(wedgeAngleScalar_C1 hw ht htπ hI).continuousOn
  have hM:=hC.measurable_piecewise (continuousOn_const (c:=(0:ℝ))) measurableSet_Iio
  have he:(Iio (1:ℝ)).piecewise (wedgeAngleScalar n weight t k) (fun _=>0)=wedgeAngleScalar n weight t k:=by
    funext s
    by_cases hs:s<1
    · exact piecewise_eq_of_mem _ _ _ hs
    · rw [piecewise_eq_of_notMem _ _ _ (show s∉Iio (1:ℝ) from hs)]
      simp [wedgeAngleScalar,Real.arccos_eq_zero.mpr (le_of_not_gt hs),radialCompactGreen]
  rw [he] at hM
  exact hM.comp (measurable_fst.inner measurable_snd)

theorem profilePrimal_measurable_common {M P:Set V}(hM:Hypersurface M)
    {c weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {W:V→V}(hW:ContinuousOn W M){J:V×V→ℝ}(hJ:Measurable J):
    Measurable (fun x=>∫ y,(J (x,y)*wedgeActualGreen weight t k x y)•
      profileTangentialTransport x y (W y)∂(ENNReal.ofReal c•surfaceMeasure M).restrict P):=by
  let μ:Measure V:=(ENNReal.ofReal c•surfaceMeasure M).restrict P
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let W₀:=M.piecewise W 0
  have hW₀:Measurable W₀:=hW.measurable_piecewise continuousOn_const hM.1.measurableSet
  have hT:Measurable (fun p:V×V=>profileTangentialTransport p.1 p.2 (W₀ p.2)):=by
    unfold profileTangentialTransport
    exact (hW₀.comp measurable_snd).sub
      (((measurable_fst.inner (hW₀.comp measurable_snd)).div
        (wedgeTransportDenom_smooth.continuous.measurable.comp (measurable_fst.inner measurable_snd))).smul
        (measurable_fst.add measurable_snd))
  have hF:Measurable (fun p:V×V=>(J p*wedgeActualGreen weight t k p.1 p.2)•
      profileTangentialTransport p.1 p.2 (W₀ p.2)):=(hJ.mul (profileGreen_measurable hw ht htπ hI)).smul hT
  have hm:=hF.stronglyMeasurable.integral_prod_right' (ν:=μ)
  convert hm.measurable using 1
  funext x
  apply integral_congr_ae
  have hMe:∀ᵐ y∂μ,y∈M:=ae_restrict_of_ae
    (Measure.ae_smul_measure (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet) _)
  filter_upwards [hMe] with y hy
  rw [show W₀ y=W y from piecewise_eq_of_mem _ _ _ hy]

theorem profileNearPrimalScaled_measurable {M P:Set V}(hM:Hypersurface M)
    {c weight t δ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {W:V→V}(hW:ContinuousOn W M):
    Measurable (profileNearPrimalScaled M P c weight t δ k W):=
  profilePrimal_measurable_common hM hw ht htπ hI hW
    (measurable_const.sub ((profileFarCutoff_smooth δ).continuous.measurable.comp (measurable_fst.inner measurable_snd)))

theorem profileNearPrimalScaled_schur_real {M P Q:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c weight t δ D κ C:ℝ}{k:ℝ→ℝ}(hc:0<c)(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hδ:0<δ)(hD:0≤D)(hκ:0≤κ)(hC:0≤C)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {W:V→V}(hW:ContinuousOn W M)
    (hRow:∀ x s,0<s→s≤max t (2*δ)→((ENNReal.ofReal c•surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n))
    (hCol:∀ y s,0<s→s≤2*δ→((ENNReal.ofReal c•surfaceMeasure M).restrict Q) (ball y s)≤ENNReal.ofReal (C*s^n)):
    Integrable (fun x=>‖profileNearPrimalScaled M P c weight t δ k W x‖^2) ((ENNReal.ofReal c•surfaceMeasure M).restrict Q) ∧
    (∫ x,‖profileNearPrimalScaled M P c weight t δ k W x‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict Q)≤
      ((3*D)^2*(4*(2:ℝ)^(n-1)*δ)^2*κ*C)*(∫ y,‖W y‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict P):=by
  have hh:=profileNearPrimalScaled_schur hM hn hc hw ht htπ hδ hD hκ hC hI hK hW hRow hCol
  have hWi:Integrable (fun y=>‖W y‖^2) ((ENNReal.ofReal c•surfaceMeasure M).restrict P):=
    ((surface_integrable_of_continuousOn hM (hW.norm.pow 2)).smul_measure ENNReal.ofReal_ne_top).restrict
  simp_rw [←ENNReal.ofReal_pow (norm_nonneg _)] at hh
  rw [←ofReal_integral_eq_lintegral_ofReal hWi (ae_of_all _ fun _=>sq_nonneg _),←ENNReal.ofReal_mul (by positivity)] at hh
  have hMe:=profileNearPrimalScaled_measurable hM (P:=P) (c:=c) (δ:=δ) hw ht htπ hI hW
  have hi:Integrable (fun x=>‖profileNearPrimalScaled M P c weight t δ k W x‖^2) ((ENNReal.ofReal c•surfaceMeasure M).restrict Q):=by
    refine ⟨(hMe.norm.pow_const 2).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [show ∀a:ℝ, ‖a^2‖=a^2 from fun a=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg a)]]
    exact hh.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _=>sq_nonneg _)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
end YauGap.Rotation
