module
public import YauGap.Rotation.ProfileTangentialDualLipLeading

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling YauGap.Limit YauGap.Harmonic
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal Classical
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem profileLipTangentScaled_integrable_bound {M P Q:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c weight t D κ C:ℝ}{k:ℝ→ℝ}(hc:0<c)(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hκ:0≤κ)(hC:0≤C)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {χ f:V→ℝ}{L:ℝ≥0}(hχ:LipschitzOnWith L χ (unitSphere n))(hχm:Measurable χ)(hχ0:∀y,0≤χ y)(hf:ContDiff ℝ ∞ f){Φ:ℝ→ℝ}(hΦ:ContDiff ℝ ∞ Φ)
    (hP:MeasurableSet P)
    (hSupport:∀y∈M,y∉P→χ y=0)
    (hRow:∀ x s,0<s→s≤2*t→((ENNReal.ofReal c•surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n))
    (hCol:∀ y s,0<s→s≤2*t→((ENNReal.ofReal c•surfaceMeasure M).restrict Q) (ball y s)≤ENNReal.ofReal (C*s^n)):
    let G(y:V):ℝ:=χ y*Φ (f y)
    let U(y:V):V:=Φ (f y)•intrinsicTraceGradient M χ y
    let W(y:V):V:=(χ y*deriv Φ (f y))•surfaceGradient M f y
    AEStronglyMeasurable (fun x=>c•actualCompactLipTangent M weight t k G (intrinsicTraceGradient M G) x) ((ENNReal.ofReal c•surfaceMeasure M).restrict Q) ∧
    Integrable (fun x=>‖c•actualCompactLipTangent M weight t k G (intrinsicTraceGradient M G) x‖^2) ((ENNReal.ofReal c•surfaceMeasure M).restrict Q) ∧
    (∫ x,‖c•actualCompactLipTangent M weight t k G (intrinsicTraceGradient M G) x‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict Q)≤
      3*((((3*(n:ℝ)+3)*D)^2*(2*(2:ℝ)^(n-1)*t)^2*κ*C)*(∫ y,‖G y‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict P))+
      3*(((3*D)^2*(4*(2:ℝ)^(n-1)*t)^2*κ*C)*(∫ y,‖U y‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict P))+
      3*(∫ x,‖profileFullPrimalScaled M P c weight t k W x‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict Q):=by
  dsimp only
  let G(y:V):ℝ:=χ y*Φ (f y)
  let U(y:V):V:=Φ (f y)•intrinsicTraceGradient M χ y
  let W(y:V):V:=(χ y*deriv Φ (f y))•surfaceGradient M f y
  let T(x:V):V:=c•actualCompactLipTangent M weight t k G (intrinsicTraceGradient M G) x
  let A:=profileZeroPrimalScaled M P c weight t k G
  let B:=profileFullPrimalScaled M P c weight t k U
  let D₀:=profileFullPrimalScaled M P c weight t k W
  let μ:Measure V:=(ENNReal.ofReal c•surfaceMeasure M).restrict Q
  have hχc:ContinuousOn χ M:=hχ.continuousOn.mono (fun y hy=>hM.2.2.1 y hy)
  have hG:ContinuousOn G M:=hχc.mul (hΦ.continuous.comp hf.continuous).continuousOn
  obtain ⟨⟨hUm,hUB⟩,⟨hWm,hWB⟩⟩:=profileLip_fields_bounded hM hχ hχm hf hΦ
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
    exact profileLipTangentScaled_decomposition hM hn hc hw ht htπ hD (div_nonneg hκ hc.le) hI hK hχ hχm hχ0 hf hΦ
      (hM.2.2.1 x hx) hP hSupport (hRow₀ x)
  obtain ⟨hAi,hAb⟩:=profileZeroPrimalScaled_schur_real hM hn hc hw ht htπ hD hκ hC hI hK hG
    (fun x s hs hst=>hRow x s hs (hst.trans (by linarith))) (fun x s hs hst=>hCol x s hs (hst.trans (by linarith)))
  obtain ⟨hBi,hBb⟩:=profileFullPrimalScaled_schur_bounded hM hn hc hw ht htπ hD hκ hC hI hK hUm hUB hRow hCol
  obtain ⟨hDi,_⟩:=profileFullPrimalScaled_schur_bounded hM hn hc hw ht htπ hD hκ hC hI hK hWm hWB hRow hCol
  change Integrable (fun x=>‖A x‖^2) μ at hAi
  change Integrable (fun x=>‖B x‖^2) μ at hBi
  change Integrable (fun x=>‖D₀ x‖^2) μ at hDi
  have hAme:Measurable A:=profileZeroPrimalScaled_measurable hM hw ht htπ hI hG
  have hBme:Measurable B:=profileFullPrimalScaled_measurable_bounded hM hw ht htπ hI hUm
  have hDme:Measurable D₀:=profileFullPrimalScaled_measurable_bounded hM hw ht htπ hI hWm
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
  refine ⟨hTme,hTi,?_⟩
  calc
    _≤∫ x,3*‖A x‖^2+3*‖B x‖^2+3*‖D₀ x‖^2∂μ:=integral_mono_ae hTi hS hle
    _=3*(∫ x,‖A x‖^2∂μ)+3*(∫ x,‖B x‖^2∂μ)+3*(∫ x,‖D₀ x‖^2∂μ):=by
      have hAB:Integrable (fun x=>3*‖A x‖^2+3*‖B x‖^2) μ:=(hAi.const_mul 3).add (hBi.const_mul 3)
      rw [integral_add hAB (hDi.const_mul 3),
        integral_add (hAi.const_mul 3) (hBi.const_mul 3),integral_const_mul,integral_const_mul,integral_const_mul]
    _≤_:=add_le_add (add_le_add (mul_le_mul_of_nonneg_left hAb (by norm_num : 0≤(3:ℝ)))
      (mul_le_mul_of_nonneg_left hBb (by norm_num : 0≤(3:ℝ)))) le_rfl

end YauGap.Rotation
