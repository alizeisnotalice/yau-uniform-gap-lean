module
public import YauGap.Rotation.ProfileTangentialDualLipTraceSupport

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace NNReal Classical
namespace YauGap.Rotation
open Geometry Hodge YauGap.Limit YauGap.Sampling YauGap.Harmonic YauGap.Separation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The same physical signed list integral of the full intrinsic
gradient of the compact potential, on and off the actual enlarged
patch. A verified normal angular upper bound B combines directly
with the verified integrated tangent list; no extra profile factor. -/
theorem profileLipTraceGradient_list_bound {M U O:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {weight t d D κ C:ℝ}{k:ℝ→ℝ}(hd:0<d)(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hD:0≤D)(hκ:0≤κ)(hC:0≤C)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (χ f:V→ℝ){L:ℝ≥0}(hχ:LipschitzOnWith L χ (unitSphere n))(hχm:Measurable χ)(hχ0:∀y,0≤χ y)(hf:ContDiff ℝ ∞ f)
    {ι:Type}(J:Finset ι)(Φ:ι→ℝ→ℝ)(hΦ:∀m,ContDiff ℝ ∞ (Φ m))
    (hU:MeasurableSet U)(hO:MeasurableSet O)(hSupp:∀y∈M,y∉U→χ y=0)
    (hSep:∀x∈M,x∉O→∀y∈M,y∈U→t≤dist x y)
    (hRow:∀ x s,0<s→s≤2*t→((ENNReal.ofReal d•surfaceMeasure M).restrict U) (ball x s)≤ENNReal.ofReal (κ*s^n))
    (hCol:∀ y s,0<s→s≤2*t→((ENNReal.ofReal d•surfaceMeasure M).restrict O) (ball y s)≤ENNReal.ofReal (C*s^n))
    {B:ℝ}(hB:0≤B)
    (hb:(∫⁻ y,ENNReal.ofReal (∑m∈J,‖d•profileNormalPhysical M c weight t k (fun x=>χ x*Φ m (f x)) y‖^2)
      ∂(ENNReal.ofReal d•surfaceMeasure M).restrict O)≤ENNReal.ofReal B):
    let G(m:ι)(x:V):ℝ:=χ x*Φ m (f x)
    (∀m∈J,Integrable (fun x=>‖d•actualCompactLipTrace M c weight t k (G m) (intrinsicTraceGradient M (G m)) x‖^2)
      (ENNReal.ofReal d•surfaceMeasure M))∧
    (∑m∈J,∫ x,‖d•actualCompactLipTrace M c weight t k (G m) (intrinsicTraceGradient M (G m)) x‖^2∂(ENNReal.ofReal d•surfaceMeasure M))≤
      2*(∑m∈J,∫ x,‖d•actualCompactLipTangent M weight t k (G m) (intrinsicTraceGradient M (G m)) x‖^2∂(ENNReal.ofReal d•surfaceMeasure M).restrict O)+2*B:=by
  dsimp only
  let G(m:ι)(x:V):ℝ:=χ x*Φ m (f x)
  let T(m:ι)(x:V):V:=d•actualCompactLipTangent M weight t k (G m) (intrinsicTraceGradient M (G m)) x
  let N(m:ι)(x:V):V:=d•profileNormalPhysical M c weight t k (G m) x
  let P(m:ι)(x:V):V:=d•actualCompactLipTrace M c weight t k (G m) (intrinsicTraceGradient M (G m)) x
  let μ:Measure V:=ENNReal.ofReal d•surfaceMeasure M
  have hGm(m:ι):Measurable (G m):=hχm.mul ((hΦ m).continuous.measurable.comp hf.continuous.measurable)
  have hN:=profileNormalList_real_of_lintegral hM hc weight t d k J G hGm hB hb
  have hT (m:ι):AEStronglyMeasurable (T m) (μ.restrict O)∧Integrable (fun x=>‖T m x‖^2) (μ.restrict O):=
    let h:=profileLipTangentScaled_integrable_bound hM hn hd hw ht htπ hD hκ hC hI hK hχ hχm hχ0 hf (hΦ m) hU hSupp hRow hCol
    ⟨h.1,h.2.1⟩
  have hP (m:ι)(hm:m∈J):Integrable (fun x=>‖P m x‖^2) (μ.restrict O)∧
      (∫ x,‖P m x‖^2∂μ.restrict O)≤2*(∫ x,‖T m x‖^2∂μ.restrict O)+2*(∫ x,‖N m x‖^2∂μ.restrict O):=
    profileLipTraceGradient_combined_bound hM hc weight t d k (G m) (hGm m)
      (hT m).1 (hT m).2 (hN.1 m hm)
  have hRow₀ (x:V) (hx:x∈M) s (hs:0<s)(hst:s≤t):((surfaceMeasure M).restrict U) (ball x s)≤ENNReal.ofReal ((κ/d)*s^n):=by
    have hh:=hRow x s hs (hst.trans (by linarith))
    rw [Measure.restrict_smul,Measure.smul_apply] at hh
    have he:ENNReal.ofReal d*ENNReal.ofReal ((κ/d)*s^n)=ENNReal.ofReal (κ*s^n):=by
      rw [←ENNReal.ofReal_mul hd.le];congr 1;field_simp [hd.ne']
    rw [←he] at hh
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top).mp hh
  have hMe:∀ᵐ x∂μ,x∈M:=Measure.ae_smul_measure
    (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet) _
  have hOut(m:ι):∀ᵐ x∂μ,x∉O→P m x=0:=by
    filter_upwards [hMe] with x hx hxo
    have hSplit:intrinsicTraceGradient M (G m)=ᵐ[surfaceMeasure M] fun y=>
      Φ m (f y)•intrinsicTraceGradient M χ y+(χ y*deriv (Φ m) (f y))•surfaceGradient M f y:=profileLip_intrinsic_product hM hχ hf (hΦ m)
    have hGsup:∀ᵐ y∂surfaceMeasure M,y∉U→G m y=0∧intrinsicTraceGradient M (G m) y=0:=by
      filter_upwards [hSplit,ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy hyM hyU
      have h0:=hSupp y hyM hyU
      have hd0:=actualSpatial_intrinsic_zero hM hχ0 h0
      rw [hy]
      simp [G,h0,hd0]
    obtain ⟨⟨_,B₀,hB₀,hUB⟩,⟨_,B₁,hB₁,hWB⟩⟩:=profileLip_fields_bounded hM hχ hχm hf (hΦ m)
    have hdB:∀ᵐ y∂surfaceMeasure M,‖intrinsicTraceGradient M (G m) y‖≤B₀+B₁:=by
      filter_upwards [hSplit,hUB,hWB] with y hy hu hw
      rw [hy]; exact (norm_add_le _ _).trans (add_le_add hu hw)
    have hGc:ContinuousOn (G m) M:=(hχ.continuousOn.mono (fun y hy=>hM.2.2.1 y hy)).mul
      ((hΦ m).continuous.comp hf.continuous).continuousOn
    have hz:=profileLipTraceGradient_zero_off_patch hM hn hc hw ht htπ hD (div_nonneg hκ hd.le)
      hI hK hGc hU (add_nonneg hB₀ hB₁) hdB hGsup hSep hRow₀ hx hxo
    simp [P,hz]
  have hIntEq(m:ι):(∫ x,‖P m x‖^2∂μ)=(∫ x,‖P m x‖^2∂μ.restrict O):=by
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards [hOut m] with x hx hxo
    simp [hx hxo]
  refine ⟨?_,?_⟩
  · intro m hm
    -- On its complement the trace itself is zero; the extension
    -- of the integrable restricted norm is the actual same function.
    exact ((integrable_indicator_iff hO).2 (hP m hm).1).congr (hOut m |>.mono fun x hx=>by
      change O.indicator (fun y=>‖P m y‖^2) x=‖P m x‖^2
      by_cases h:x∈O
      · simp [h]
      · simp [h,hx h])
  · change (∑m∈J,∫ x,‖P m x‖^2∂μ)≤_
    simp_rw [hIntEq]
    have hh:=Finset.sum_le_sum (s:=J) (fun m hm=>(hP m hm).2)
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at hh
    exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hN.2 (by norm_num : 0≤(2:ℝ))))

end YauGap.Rotation
