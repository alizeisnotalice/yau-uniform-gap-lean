module
public import YauGap.Rotation.RootWedgeReverseSchur
public import YauGap.Rotation.RootWedgeValueSchur


@[expose] public noncomputable section
open MeasureTheory Metric Set Filter
open scoped ENNReal BigOperators Topology
namespace YauGap.Rotation
variable {X:Type*}[PseudoMetricSpace X][SecondCountableTopology X][MeasurableSpace X][BorelSpace X]

/-- Actual order-(n−1) truncated Riesz surface-to-volume bound, from literal
ball growth and geometric dyadic Schur. There is no global Schur row bound
at the singular diagonal and none is assumed. -/
theorem root_wedge_truncated_value_schur (μ ν:Measure X)[SFinite μ][SFinite ν]
    (d:ℕ){r κ V:ℝ}(hr:0<r)(hκ:0≤κ)(hV:0≤V)
    (hRow:∀x s,0<s→s≤r→μ (ball x s)≤ENNReal.ofReal (κ*s^(d+1)))
    (hCol:∀y s,0<s→s≤r→ν (ball y s)≤ENNReal.ofReal (V*s^(d+2)))
    (a:X→ℝ≥0∞)(ha:Measurable a):
    (∫⁻ x,(∫⁻ y,rootWedgeMetricTruncated d r x y*a y∂μ)^2∂ν)≤
      12*(ENNReal.ofReal (((2:ℝ)^d)^2*κ*V*r^3)*(∫⁻ y,a y^2∂μ)):=by
  let u (j:ℕ)(x:X):=∫⁻ y,rootWedgeMetricAnnulus d (rootWedgeDyadicRadius r j) x y*a y∂μ
  have hM (j:ℕ):Measurable (u j):=
    ((root_wedge_metric_annulus_measurable (X:=X) d _).mul (ha.comp measurable_snd)).lintegral_prod_right'
  have hB (j:ℕ): (∫⁻ x,(u j x)^2∂ν)≤ENNReal.ofReal ((1/2:ℝ)^j)*
      (ENNReal.ofReal (((2:ℝ)^d)^2*κ*V*r^3)*(∫⁻ y,a y^2∂μ)):=by
    let h:=rootWedgeDyadicRadius r j
    have hh:0<h:=by unfold h rootWedgeDyadicRadius;positivity
    have hle:h≤r:=root_wedge_dyadicRadius_le hr.le _
    refine (root_wedge_value_annulus_schur μ ν d hh hκ hV (by positivity)
      (rootWedgeMetricAnnulus d h) (root_wedge_metric_annulus_measurable d h) (root_wedge_metric_annulus_support d h)
      (root_wedge_metric_annulus_size d hh) (fun x=>hRow x h hh hle) (fun y=>hCol y h hh hle) a ha).trans ?_
    rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    let q:ℝ:=(1/2:ℝ)^j
    have hq:0≤q:=by positivity
    have hq1:q≤1:=pow_le_one₀ (by norm_num) (by norm_num)
    have hq3:q^3≤q:=by
      calc
        _=q*q^2:=by ring
        _≤q*1:=mul_le_mul_of_nonneg_left (pow_le_one₀ hq hq1) hq
        _=_:=mul_one _
    change ((2:ℝ)^d)^2*κ*V*(r*q)^3≤q*(((2:ℝ)^d)^2*κ*V*r^3)
    rw [mul_pow]
    calc
      _=(((2:ℝ)^d)^2*κ*V*r^3)*q^3:=by ring
      _≤(((2:ℝ)^d)^2*κ*V*r^3)*q:=mul_le_mul_of_nonneg_left hq3 (by positivity)
      _=_:=mul_comm _ _
  have hEq(x:X):(∫⁻ y,rootWedgeMetricTruncated d r x y*a y∂μ)=∑' j,u j x:=by
    simp_rw [root_wedge_metric_truncated_tsum d hr,←ENNReal.tsum_mul_right]
    exact lintegral_tsum (fun j=>(((root_wedge_metric_annulus_measurable (X:=X) d _).comp (measurable_const.prodMk measurable_id)).mul ha).aemeasurable)
  simp_rw [hEq]
  exact root_wedge_ennreal_dyadic ν u hM _ hB


end YauGap.Rotation
