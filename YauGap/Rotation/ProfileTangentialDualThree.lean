module
public import YauGap.Rotation.ProfileTangentialDualLeading

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal Classical
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem profileFullPrimalScaled_measurable {M P:Set V}(hM:Hypersurface M)
    {c weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {W:V→V}(hW:ContinuousOn W M):
    Measurable (profileFullPrimalScaled M P c weight t k W):=by
  have h:=profilePrimal_measurable_common hM (P:=P) (c:=c) hw ht htπ hI hW
    (show Measurable (fun _:V×V=>(1:ℝ)) from measurable_const)
  unfold profileFullPrimalScaled
  simpa only [one_mul] using h

theorem profileTangentScaled_three_bound {M P Q:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c weight t D κ C:ℝ}{k:ℝ→ℝ}(hc:0<c)(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hκ:0≤κ)(hC:0≤C)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {χ f:V→ℝ}(hχ:ContDiff ℝ 1 χ)(hf:ContDiff ℝ 1 f){Φ:ℝ→ℝ}(hΦ:ContDiff ℝ 1 Φ)
    (hP:MeasurableSet P)
    (hSupport:∀y∈M,y∉P→χ y=0∧surfaceGradient M χ y=0)
    (hRow:∀ x s,0<s→s≤2*t→((ENNReal.ofReal c•surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n))
    (hCol:∀ y s,0<s→s≤2*t→((ENNReal.ofReal c•surfaceMeasure M).restrict Q) (ball y s)≤ENNReal.ofReal (C*s^n)):
    let G(y:V):ℝ:=χ y*Φ (f y)
    let U(y:V):V:=Φ (f y)•surfaceGradient M χ y
    let W(y:V):V:=(χ y*deriv Φ (f y))•surfaceGradient M f y
    (∫ x,‖c•surfaceKernelTangentLimit M weight t k G x‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict Q)≤
      3*((((3*(n:ℝ)+3)*D)^2*(2*(2:ℝ)^(n-1)*t)^2*κ*C)*(∫ y,‖G y‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict P))+
      3*(((3*D)^2*(4*(2:ℝ)^(n-1)*t)^2*κ*C)*(∫ y,‖U y‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict P))+
      3*(∫ x,‖profileFullPrimalScaled M P c weight t k W x‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict Q):=by
  dsimp only
  let G(y:V):ℝ:=χ y*Φ (f y)
  let U(y:V):V:=Φ (f y)•surfaceGradient M χ y
  let W(y:V):V:=(χ y*deriv Φ (f y))•surfaceGradient M f y
  let T(x:V):V:=c•surfaceKernelTangentLimit M weight t k G x
  let A:=profileZeroPrimalScaled M P c weight t k G
  let B:=profileFullPrimalScaled M P c weight t k U
  let D₀:=profileFullPrimalScaled M P c weight t k W
  let μ:Measure V:=(ENNReal.ofReal c•surfaceMeasure M).restrict Q
  have hG:ContDiff ℝ 1 G:=hχ.mul (hΦ.comp hf)
  have hU:ContinuousOn U M:=(hΦ.continuous.comp hf.continuous).continuousOn.smul
    (continuousOn_surfaceGradient hM.2.2.2.1 hχ)
  have hW:ContinuousOn W M:=(hχ.continuous.mul ((hΦ.continuous_deriv (by simp)).comp hf.continuous)).continuousOn.smul
    (continuousOn_surfaceGradient hM.2.2.2.1 hf)
  have hRow₀(x:V) s (hs:0<s)(hst:s≤t):((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal ((κ/c)*s^n):=by
    have hh:=hRow x s hs (hst.trans (by linarith))
    rw [Measure.restrict_smul,Measure.smul_apply] at hh
    have he:ENNReal.ofReal c*ENNReal.ofReal ((κ/c)*s^n)=ENNReal.ofReal (κ*s^n):=by
      rw [←ENNReal.ofReal_mul hc.le];congr 1;field_simp [hc.ne']
    rw [←he] at hh
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp hh
  have hm:∀ᵐ x∂μ,x∈M:=ae_restrict_of_ae
    (Measure.ae_smul_measure (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet) _)
  have he:T=ᵐ[μ] (fun x=>A x-(B x+D₀ x)):=by
    filter_upwards [hm] with x hx
    exact profileTangentScaled_decomposition hM hn hc hw ht htπ hD (div_nonneg hκ hc.le) hI hK hχ hf hΦ
      (hM.2.2.1 x hx) hP hSupport (hRow₀ x)
  obtain ⟨hAi,hAb⟩:=profileZeroPrimalScaled_schur_real hM hn hc hw ht htπ hD hκ hC hI hK hG.continuous.continuousOn
    (fun x s hs hst=>hRow x s hs (hst.trans (by linarith))) (fun x s hs hst=>hCol x s hs (hst.trans (by linarith)))
  obtain ⟨hBi,hBb⟩:=profileFullPrimalScaled_schur_real hM hn hc hw ht htπ hD hκ hC hI hK hU hRow hCol
  obtain ⟨hDi,_⟩:=profileFullPrimalScaled_schur_real hM hn hc hw ht htπ hD hκ hC hI hK hW hRow hCol
  change Integrable (fun x=>‖A x‖^2) μ at hAi
  change Integrable (fun x=>‖B x‖^2) μ at hBi
  change Integrable (fun x=>‖D₀ x‖^2) μ at hDi
  have hAme:Measurable A:=profileZeroPrimalScaled_measurable hM hw ht htπ hI hG.continuous.continuousOn
  have hBme:Measurable B:=profileFullPrimalScaled_measurable hM hw ht htπ hI hU
  have hDme:Measurable D₀:=profileFullPrimalScaled_measurable hM hw ht htπ hI hW
  have hTme:AEStronglyMeasurable T μ:=(hAme.sub (hBme.add hDme)).aestronglyMeasurable.congr he.symm
  have hle:∀ᵐ x∂μ,‖T x‖^2≤3*‖A x‖^2+3*‖B x‖^2+3*‖D₀ x‖^2:=by
    filter_upwards [he] with x hx
    rw [hx]
    have hh:(‖A x-(B x+D₀ x)‖:ℝ)≤‖A x‖+‖B x‖+‖D₀ x‖:=
      (norm_sub_le _ _).trans (by linarith [norm_add_le (B x) (D₀ x)])
    refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
    nlinarith [sq_nonneg (‖A x‖-‖B x‖),sq_nonneg (‖A x‖-‖D₀ x‖),sq_nonneg (‖B x‖-‖D₀ x‖)]
  have hS:Integrable (fun x=>3*‖A x‖^2+3*‖B x‖^2+3*‖D₀ x‖^2) μ:=
    ((hAi.const_mul 3).add (hBi.const_mul 3)).add (hDi.const_mul 3)
  have hTi:Integrable (fun x=>‖T x‖^2) μ:=by
    apply hS.mono' (hTme.norm.pow 2)
    filter_upwards [hle] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hx
  calc
    _≤∫ x,3*‖A x‖^2+3*‖B x‖^2+3*‖D₀ x‖^2∂μ:=integral_mono_ae hTi hS hle
    _=3*(∫ x,‖A x‖^2∂μ)+3*(∫ x,‖B x‖^2∂μ)+3*(∫ x,‖D₀ x‖^2∂μ):=by
      have hAB:Integrable (fun x=>3*‖A x‖^2+3*‖B x‖^2) μ:=(hAi.const_mul 3).add (hBi.const_mul 3)
      rw [integral_add hAB (hDi.const_mul 3),
        integral_add (hAi.const_mul 3) (hBi.const_mul 3),integral_const_mul,integral_const_mul,integral_const_mul]
    _≤_:=add_le_add (add_le_add (mul_le_mul_of_nonneg_left hAb (by norm_num : 0≤(3:ℝ)))
      (mul_le_mul_of_nonneg_left hBb (by norm_num : 0≤(3:ℝ)))) le_rfl

end YauGap.Rotation
