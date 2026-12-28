module
public import YauGap.Rotation.RootWedgeTruncatedSchur

@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal BigOperators Topology
namespace YauGap.Rotation
variable {X:Type*}[PseudoMetricSpace X][SecondCountableTopology X][MeasurableSpace X][BorelSpace X]

/-- Schur on the actual annulus for the order n compact scalar kernel.
The two different ball dimensions produce exactly h in the squared norm. -/
theorem root_wedge_derivative_reverse_annulus_schur (μ ν:Measure X)[SFinite μ][SFinite ν]
    (d:ℕ) {h κ V C:ℝ}(hh:0<h)(hκ:0≤κ)(hV:0≤V)(hC:0≤C)
    (k:X→X→ℝ≥0∞)(hk:Measurable (Function.uncurry k))
    (hSupport:∀x y,y∉ball x h→k x y=0)
    (hK:∀x y,k x y≤ENNReal.ofReal (C/h^d))
    (hRow:∀x,μ (ball x h)≤ENNReal.ofReal (κ*h^(d+1)))
    (hCol:∀y,ν (ball y h)≤ENNReal.ofReal (V*h^d))
    (a:X→ℝ≥0∞)(ha:Measurable a) :
    (∫⁻ x,(∫⁻ y,k x y*a y∂μ)^2∂ν)≤ENNReal.ofReal (C^2*κ*V*h)*(∫⁻ y,a y^2∂μ) := by
  let D:=ENNReal.ofReal (C/h^d)
  have hR (x:X):(∫⁻ y,k x y∂μ)≤D*ENNReal.ofReal (κ*h^(d+1)):=by
    calc
      _≤∫⁻ y,(ball x h).indicator (fun _=>D) y∂μ:=by
        apply lintegral_mono
        intro y
        by_cases hy:y∈ball x h
        · simpa only [indicator_of_mem hy] using hK x y
        · simp [hSupport x y hy, indicator_of_notMem hy]
      _=D*μ (ball x h):=by rw [lintegral_indicator measurableSet_ball,lintegral_const,Measure.restrict_apply_univ]
      _≤_:=mul_le_mul_right (hRow x) _
  have hL (y:X):(∫⁻ x,k x y∂ν)≤D*ENNReal.ofReal (V*h^d):=by
    calc
      _≤∫⁻ x,(ball y h).indicator (fun _=>D) x∂ν:=by
        apply lintegral_mono
        intro x
        by_cases hx:x∈ball y h
        · simpa only [indicator_of_mem hx] using hK x y
        · have hy:y∉ball x h:=by simpa [mem_ball,dist_comm] using hx
          simp [hSupport x y hy, indicator_of_notMem hx]
      _=D*ν (ball y h):=by rw [lintegral_indicator measurableSet_ball,lintegral_const,Measure.restrict_apply_univ]
      _≤_:=mul_le_mul_right (hCol y) _
  refine (root_wedge_schur_sq μ ν k hk a ha _ _ hR hL).trans_eq ?_
  congr 1
  dsimp[D]
  rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [pow_succ]
  field_simp


/-- Actual order-n truncated Riesz surface-to-volume bound, from literal
ball growth and geometric dyadic Schur. There is no global Schur row bound
at the singular diagonal and none is assumed. -/
theorem root_wedge_truncated_reverse_schur (μ ν:Measure X)[SFinite μ][SFinite ν]
    (d:ℕ){r κ V:ℝ}(hr:0<r)(hκ:0≤κ)(hV:0≤V)
    (hRow:∀x s,0<s→s≤r→μ (ball x s)≤ENNReal.ofReal (κ*s^(d+1)))
    (hCol:∀y s,0<s→s≤r→ν (ball y s)≤ENNReal.ofReal (V*s^d))
    (a:X→ℝ≥0∞)(ha:Measurable a):
    (∫⁻ x,(∫⁻ y,rootWedgeMetricTruncated d r x y*a y∂μ)^2∂ν)≤
      12*(ENNReal.ofReal (((2:ℝ)^d)^2*κ*V*r)*(∫⁻ y,a y^2∂μ)):=by
  let u (j:ℕ)(x:X):=∫⁻ y,rootWedgeMetricAnnulus d (rootWedgeDyadicRadius r j) x y*a y∂μ
  have hM (j:ℕ):Measurable (u j):=
    ((root_wedge_metric_annulus_measurable (X:=X) d _).mul (ha.comp measurable_snd)).lintegral_prod_right'
  have hB (j:ℕ): (∫⁻ x,(u j x)^2∂ν)≤ENNReal.ofReal ((1/2:ℝ)^j)*
      (ENNReal.ofReal (((2:ℝ)^d)^2*κ*V*r)*(∫⁻ y,a y^2∂μ)):=by
    let h:=rootWedgeDyadicRadius r j
    have hh:0<h:=by unfold h rootWedgeDyadicRadius;positivity
    have hle:h≤r:=root_wedge_dyadicRadius_le hr.le _
    refine (root_wedge_derivative_reverse_annulus_schur μ ν d hh hκ hV (by positivity)
      (rootWedgeMetricAnnulus d h) (root_wedge_metric_annulus_measurable d h) (root_wedge_metric_annulus_support d h)
      (root_wedge_metric_annulus_size d hh) (fun x=>hRow x h hh hle) (fun y=>hCol y h hh hle) a ha).trans_eq ?_
    rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
    congr 1
    congr 1
    unfold h rootWedgeDyadicRadius
    ring
  have hEq(x:X):(∫⁻ y,rootWedgeMetricTruncated d r x y*a y∂μ)=∑' j,u j x:=by
    simp_rw [root_wedge_metric_truncated_tsum d hr,←ENNReal.tsum_mul_right]
    exact lintegral_tsum (fun j=>(((root_wedge_metric_annulus_measurable (X:=X) d _).comp (measurable_const.prodMk measurable_id)).mul ha).aemeasurable)
  simp_rw [hEq]
  exact root_wedge_ennreal_dyadic ν u hM _ hB


end YauGap.Rotation
