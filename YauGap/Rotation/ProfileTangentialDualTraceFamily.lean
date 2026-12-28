module
public import YauGap.Rotation.ProfileTangentialDualTraceSupport

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace Classical
namespace YauGap.Rotation
open Geometry Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The same physical signed list integral of the full intrinsic
gradient of the compact potential, on and off the actual enlarged
patch. A verified normal angular upper bound B combines directly
with the verified integrated tangent list; no extra profile factor. -/
theorem profileTraceGradient_list_bound {M U O:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {weight t d D κ C:ℝ}{k:ℝ→ℝ}(hd:0<d)(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hD:0≤D)(hκ:0≤κ)(hC:0≤C)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (χ f:V→ℝ)(hχ:ContDiff ℝ 1 χ)(hf:ContDiff ℝ 1 f)
    {ι:Type}(J:Finset ι)(Φ:ι→ℝ→ℝ)(hΦ:∀m,ContDiff ℝ 1 (Φ m))
    (hU:MeasurableSet U)(hO:MeasurableSet O)(hSupp:∀y∈M,y∉U→χ y=0∧surfaceGradient M χ y=0)
    (hSep:∀x∈M,x∉O→∀y∈M,y∈U→t≤dist x y)
    (hRow:∀ x s,0<s→s≤2*t→((ENNReal.ofReal d•surfaceMeasure M).restrict U) (ball x s)≤ENNReal.ofReal (κ*s^n))
    (hCol:∀ y s,0<s→s≤2*t→((ENNReal.ofReal d•surfaceMeasure M).restrict O) (ball y s)≤ENNReal.ofReal (C*s^n))
    {B:ℝ}(hB:0≤B)
    (hb:(∫⁻ y,ENNReal.ofReal (∑m∈J,‖d•profileNormalPhysical M c weight t k (fun x=>χ x*Φ m (f x)) y‖^2)
      ∂(ENNReal.ofReal d•surfaceMeasure M).restrict O)≤ENNReal.ofReal B):
    let G(m:ι)(x:V):ℝ:=χ x*Φ m (f x)
    (∀m∈J,Integrable (fun x=>‖d•surfaceKernelTraceGradient M c weight t k (G m) x‖^2)
      (ENNReal.ofReal d•surfaceMeasure M))∧
    (∑m∈J,∫ x,‖d•surfaceKernelTraceGradient M c weight t k (G m) x‖^2∂(ENNReal.ofReal d•surfaceMeasure M))≤
      2*(∑m∈J,∫ x,‖d•surfaceKernelTangentLimit M weight t k (G m) x‖^2∂(ENNReal.ofReal d•surfaceMeasure M).restrict O)+2*B:=by
  dsimp only
  let G(m:ι)(x:V):ℝ:=χ x*Φ m (f x)
  let T(m:ι)(x:V):V:=d•surfaceKernelTangentLimit M weight t k (G m) x
  let N(m:ι)(x:V):V:=d•profileNormalPhysical M c weight t k (G m) x
  let P(m:ι)(x:V):V:=d•surfaceKernelTraceGradient M c weight t k (G m) x
  let μ:Measure V:=ENNReal.ofReal d•surfaceMeasure M
  have hGs(m:ι):ContDiff ℝ 1 (G m):=hχ.mul ((hΦ m).comp hf)
  have hN:=profileNormalList_real_of_lintegral hM hc weight t d k J G (fun m=>(hGs m).continuous.measurable) hB hb
  have hT (m:ι):AEStronglyMeasurable (T m) (μ.restrict O)∧Integrable (fun x=>‖T m x‖^2) (μ.restrict O):=
    let h:=profileTangentScaled_integrable_bound hM hn hd hw ht htπ hD hκ hC hI hK hχ hf (hΦ m) hU hSupp hRow hCol
    ⟨h.1,h.2.1⟩
  have hP (m:ι)(hm:m∈J):Integrable (fun x=>‖P m x‖^2) (μ.restrict O)∧
      (∫ x,‖P m x‖^2∂μ.restrict O)≤2*(∫ x,‖T m x‖^2∂μ.restrict O)+2*(∫ x,‖N m x‖^2∂μ.restrict O):=
    profileTraceGradient_combined_bound hM hc weight t d k (G m) (hGs m).continuous.measurable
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
    have hGsup:∀ y∈M,y∉U→G m y=0∧surfaceGradient M (G m) y=0:=by
      intro y hy hyU
      obtain ⟨h0,h1⟩:=hSupp y hy hyU
      simp [G,h0,profileTangential_derivative_split hχ hf (hΦ m),h1]
    have hz:=profileTraceGradient_zero_off_patch hM hn hc hw ht htπ hD (div_nonneg hκ hd.le)
      hI hK (hGs m) hU hGsup hSep hRow₀ hx hxo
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
