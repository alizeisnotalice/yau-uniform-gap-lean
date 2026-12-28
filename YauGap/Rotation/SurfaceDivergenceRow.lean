module
public import YauGap.Rotation.SurfaceDivergenceKernel
public import YauGap.Rotation.RootWedgeTangentialPhysical

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Direct geometric-series row bound for the integrable order-one kernel. -/
theorem surface_divergence_order_row {F:Type*}[PseudoMetricSpace F]
    [SecondCountableTopology F][MeasurableSpace F][BorelSpace F]
    (μ:Measure F)(d:ℕ){t κ:ℝ}(ht:0<t)(hκ:0≤κ)(x:F)
    (hRow:∀ s,0<s→s≤t→μ (ball x s)≤ENNReal.ofReal (κ*s^(d+1))) :
    (∫⁻ y,rootWedgeMetricTruncated d t x y∂μ)≤ENNReal.ofReal (2*(2:ℝ)^d*κ*t):=by
  let h:=rootWedgeDyadicRadius t
  let u (j:ℕ):ℝ≥0∞:=∫⁻ y,rootWedgeMetricAnnulus d (h j) x y∂μ
  have hB (j:ℕ):u j≤ENNReal.ofReal ((2:ℝ)^d*κ*(h j)):=by
    have hp:0<h j:=by unfold h rootWedgeDyadicRadius; positivity
    have hl:h j≤t:=root_wedge_dyadicRadius_le ht.le j
    let C:=ENNReal.ofReal ((2:ℝ)^d/(h j)^d)
    calc
      _≤∫⁻ y,(ball x (h j)).indicator (fun _=>C) y∂μ:=by
        apply lintegral_mono
        intro y
        by_cases hy:y∈ball x (h j)
        · simpa [indicator_of_mem hy,C] using root_wedge_metric_annulus_size d hp x y
        · rw [indicator_of_notMem hy,root_wedge_metric_annulus_support d _ x y hy]
      _=C*μ (ball x (h j)):=by rw [lintegral_indicator measurableSet_ball,lintegral_const,Measure.restrict_apply_univ]
      _≤C*ENNReal.ofReal (κ*(h j)^(d+1)):=mul_le_mul_right (hRow _ hp hl) _
      _=_:=by
        rw [←ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [pow_succ]
        field_simp
  simp_rw [root_wedge_metric_truncated_tsum d ht]
  have hM (j:ℕ):AEMeasurable (rootWedgeMetricAnnulus d (h j) x) μ :=
    ((root_wedge_metric_annulus_measurable (X:=F) d (h j)).comp
      (measurable_const.prodMk measurable_id)).aemeasurable
  rw [lintegral_tsum hM]
  change (∑' j,u j)≤_
  refine (tsum_le_tsum hB).trans_eq ?_
  have hE:(fun j=>ENNReal.ofReal ((2:ℝ)^d*κ*h j))=
      fun j=>ENNReal.ofReal ((2:ℝ)^d*κ*t)*ENNReal.ofReal ((1/2:ℝ)^j):=by
    funext j
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold h rootWedgeDyadicRadius
    ring
  rw [hE,ENNReal.tsum_mul_left,←ENNReal.ofReal_tsum_of_nonneg (fun _=>by positivity)
    (summable_geometric_of_abs_lt_one (by norm_num)),tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    ←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The actual compact Green kernel is integrable on every local source
restriction satisfying the original order n upper growth. -/
theorem surface_divergence_kernel_integrable {M P:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t D κ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hD:0≤D)(hκ:0≤κ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (x:V)(hx:‖x‖=1)
    (hRow:∀ s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    Integrable (wedgeActualGreen weight t k x) ((surfaceMeasure M).restrict P):=by
  let μ:Measure V:=(surfaceMeasure M).restrict P
  have ha:=ae_restrict_of_ae (s:=P) (μ:=surfaceMeasure M) (surfaceKernelRegularized_ae_tendsto hM (by omega : 0<n) weight t k x hx)
  have hm:AEStronglyMeasurable (wedgeActualGreen weight t k x) μ :=
    aestronglyMeasurable_of_tendsto_ae (f:=fun j=>surfaceKernelRegularized weight t k x j)
      atTop (fun j=>(surfaceKernelRegularized_C1 hw ht htπ hI x j).continuous.aestronglyMeasurable) ha
  refine ⟨hm,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_eq_abs]
  have hMems:∀ᵐ y∂μ,y∈M:=ae_restrict_of_ae (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)
  have hne:∀ᵐ y∂μ,y≠x:=ae_restrict_of_ae (μ:=surfaceMeasure M) (by
    rw [ae_iff]; simpa using Absorption.surfaceMeasure_singleton (by omega : 0<n) M x)
  have hB:(∫⁻ y,ENNReal.ofReal |wedgeActualGreen weight t k x y|∂μ)≤
      ENNReal.ofReal D*(∫⁻ y,rootWedgeMetricTruncated (n-1) t x y∂μ):=by
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    · apply lintegral_mono_ae
      filter_upwards [hMems,hne] with y hy hxy
      let l:=Real.arccos ⟪x,y⟫_ℝ
      have hl:0≤l:=Real.arccos_nonneg _
      by_cases hs:0<l∧l<t
      · refine le_trans ?_ (mul_le_mul_right (root_wedge_order_kernel_le_metric hn hx
          (hM.2.2.1 y hy) hxy.symm t) _)
        rw [wedgeOrderOneKernel,if_pos hs,←ENNReal.ofReal_mul hD]
        exact ENNReal.ofReal_le_ofReal (hK l hs)
      · have hz:radialCompactGreen n weight t k l=0:=by simp [radialCompactGreen,hs]
        change ENNReal.ofReal |radialCompactGreen n weight t k l|≤_
        rw [hz,abs_zero,ENNReal.ofReal_zero]; exact zero_le
  have hr:=surface_divergence_order_row μ (n-1) ht hκ x
    (fun s hs hst=>by simpa only [Nat.sub_add_cancel (by omega : 1≤n)] using hRow s hs hst)
  exact hB.trans_lt ((mul_le_mul_right hr _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))

end YauGap.Rotation
