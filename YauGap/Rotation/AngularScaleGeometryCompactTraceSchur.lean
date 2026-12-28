module
public import YauGap.Rotation.AngularScaleGeometryTraceReal
public import YauGap.Rotation.SurfaceDivergenceSchur
public import YauGap.Rotation.ExponentialCompactTraceLp

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
open Geometry Hodge Sampling

variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem angularScale_compact_order_measurable (n:ℕ)(t:ℝ):
    Measurable (uncurry (rootWedgeMetricTruncated (X:=LocalAmbient n) (n-1) t)):=by
  have hm:Measurable (fun p:LocalAmbient n×LocalAmbient n=>dist p.1 p.2):=measurable_fst.dist measurable_snd
  unfold rootWedgeMetricTruncated uncurry
  exact (measurable_const.div (hm.pow_const (n-1))).ennreal_ofReal.ite
    ((measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)) measurable_const

/-- Actual same-surface Schur estimate for the integrable order-one
metric kernel, valid with a fixed-M growth bound, not a sequence
uniform curvature assertion. -/
theorem angularScale_compact_order_schur (n:ℕ)(hn:2≤n)
    (μ:Measure (LocalAmbient n))[SFinite μ] {t κ:ℝ}(ht:0<t)(hκ:0≤κ)
    (hGrowth:∀x s,0<s→s≤t→μ (ball x s)≤ENNReal.ofReal (κ*s^n))
    (A:LocalAmbient n→ℝ≥0∞)(hA:Measurable A):
    (∫⁻ x,(∫⁻ y,rootWedgeMetricTruncated (n-1) t x y*A y∂μ)^2∂μ)≤
      ENNReal.ofReal ((2*(2:ℝ)^(n-1)*κ*t)^2)*(∫⁻ y,A y^2∂μ):=by
  let K:=rootWedgeMetricTruncated (X:=LocalAmbient n) (n-1) t
  let B:=2*(2:ℝ)^(n-1)*κ*t
  have hrow(x:LocalAmbient n):(∫⁻y,K x y∂μ)≤ENNReal.ofReal B:=
    surface_divergence_order_row μ (n-1) ht hκ x (fun s hs hst=>by
      simpa only [Nat.sub_add_cancel (by omega:1≤n)] using hGrowth x s hs hst)
  have hcol(y:LocalAmbient n):(∫⁻x,K x y∂μ)≤ENNReal.ofReal B:=by
    refine le_trans ?_ (hrow y)
    apply lintegral_mono
    intro x
    simp [K,rootWedgeMetricTruncated,dist_comm x y]
  have hs:=root_wedge_schur_sq μ μ K (angularScale_compact_order_measurable n t) A hA _ _ hrow hcol
  rw [←pow_two,←ENNReal.ofReal_pow (show 0≤B by dsimp [B];positivity)] at hs
  exact hs

theorem angularScale_compact_order_operator (n:ℕ)(hn:2≤n)
    (μ:Measure (LocalAmbient n))[SFinite μ] {t κ C:ℝ}(ht:0<t)(hκ:0≤κ)(hC:0≤C)
    (hGrowth:∀x s,0<s→s≤t→μ (ball x s)≤ENNReal.ofReal (κ*s^n))
    (A:LocalAmbient n→ℝ≥0∞)(hA:Measurable A)
    {F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F][CompleteSpace F]
    (K:LocalAmbient n→LocalAmbient n→F)
    (hDom:∀ᵐ x∂μ,∀ᵐ y∂μ,ENNReal.ofReal ‖K x y‖≤ENNReal.ofReal C*
      rootWedgeMetricTruncated (n-1) t x y*A y):
    (∫⁻ x,ENNReal.ofReal (‖∫ y,K x y∂μ‖^2)∂μ)≤
      ENNReal.ofReal ((C*(2*(2:ℝ)^(n-1)*κ*t))^2)*(∫⁻ y,A y^2∂μ):=by
  let B:=fun x=>∫⁻ y,rootWedgeMetricTruncated (n-1) t x y*A y∂μ
  have hm:Measurable B:=((angularScale_compact_order_measurable n t).mul (hA.comp measurable_snd)).lintegral_prod_right'
  have hp:∀ᵐ x∂μ,ENNReal.ofReal ‖∫ y,K x y∂μ‖≤ENNReal.ofReal C*B x:=by
    filter_upwards [hDom] with x hx
    rw [ofReal_norm,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae (hx.mono (fun y hy=>by rw [←ofReal_norm];simpa only [mul_assoc] using hy)))
  calc
    _≤∫⁻ x,ENNReal.ofReal (C^2)*B x^2∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [hp] with x hx
      rw [ENNReal.ofReal_pow (norm_nonneg _),ENNReal.ofReal_pow hC,←mul_pow]
      exact pow_le_pow_left₀ zero_le hx 2
    _=ENNReal.ofReal (C^2)*(∫⁻ x,B x^2∂μ):=lintegral_const_mul _ (hm.pow_const 2)
    _≤ENNReal.ofReal (C^2)*(ENNReal.ofReal ((2*(2:ℝ)^(n-1)*κ*t)^2)*(∫⁻ y,A y^2∂μ)):=
      mul_le_mul_right (angularScale_compact_order_schur n hn μ ht hκ hGrowth A hA) _
    _=_:=by rw [←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg C),←mul_pow]

end YauGap.Rotation
