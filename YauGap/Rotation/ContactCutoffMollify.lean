module
public import YauGap.Rotation.ContactChartWeak
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Genuine Lipschitz cutoff approximation. Differentiate an actual
normalized convolution by dominated Lipschitz difference quotients
and Rademacher; invoke the proved Lebesgue differentiation theorem
on the actual derivative (not on an ambient derivative of a trace). -/
@[expose] public noncomputable section
open Set Filter Function MeasureTheory Metric ContinuousLinearMap
open scoped Topology ContDiff BigOperators NNReal Convolution Pointwise
namespace YauGap.Rotation

variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ:Measure V} [μ.IsAddHaarMeasure]

def contactCutoffBump (q:ℝ) (hq:0<q) (k:ℕ) : ContDiffBump (0:V) :=
  ⟨q/(2*((k:ℝ)+1)),q/((k:ℝ)+1),by positivity,by
    apply div_lt_div_of_pos_left hq (by positivity)
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]⟩

def contactCutoffMollify (μ:Measure V) [μ.IsAddHaarMeasure] (q:ℝ) (hq:0<q) (k:ℕ)
    (f:V→ℝ) : V→ℝ :=
  (contactCutoffBump q hq k).normed μ ⋆[lsmul ℝ ℝ,μ] f

theorem contactCutoffMollify_smooth {q:ℝ} (hq:0<q) (k:ℕ) {f:V→ℝ}
    (hf:Continuous f) : ContDiff ℝ ∞ (contactCutoffMollify μ q hq k f) :=
  ((contactCutoffBump q hq k : ContDiffBump (0:V)).hasCompactSupport_normed (μ:=μ)).contDiff_convolution_left
    (lsmul ℝ ℝ) ((contactCutoffBump q hq k).contDiff_normed (μ:=μ)) hf.locallyIntegrable

theorem contactCutoffMollify_support {q:ℝ} (hq:0<q) (k:ℕ) {f:V→ℝ}
    (hf:HasCompactSupport f) :
    tsupport (contactCutoffMollify μ q hq k f) ⊆ closedBall 0 q + tsupport f := by
  let K:=closedBall (0:V) q+tsupport f
  have hK:IsCompact K:=(isCompact_closedBall _ _).add hf.isCompact
  apply closure_minimal _ hK.isClosed
  have hB:support ((contactCutoffBump q hq k : ContDiffBump (0:V)).normed μ)⊆closedBall 0 q:=by
    rw [ContDiffBump.support_normed_eq]
    apply ball_subset_closedBall.trans
    apply closedBall_subset_closedBall
    change q/((k:ℝ)+1)≤q
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith [Nat.cast_nonneg (α:=ℝ) k])
  exact (support_convolution_subset (lsmul ℝ ℝ)).trans (add_subset_add hB (subset_tsupport _))

theorem contactCutoffMollify_compact {q:ℝ} (hq:0<q) (k:ℕ) {f:V→ℝ}
    (hf:HasCompactSupport f) : HasCompactSupport (contactCutoffMollify μ q hq k f) :=
  ((contactCutoffBump q hq k : ContDiffBump (0:V)).hasCompactSupport_normed (μ:=μ)).convolution
    (lsmul ℝ ℝ) hf

theorem contactCutoffMollify_nonneg {q:ℝ} (hq:0<q) (k:ℕ) {f:V→ℝ}
    (hf:∀ x,0≤f x) (x:V) : 0≤contactCutoffMollify μ q hq k f x := by
  unfold contactCutoffMollify
  rw [convolution_def]
  exact integral_nonneg fun y=>mul_nonneg (ContDiffBump.nonneg_normed _ _) (hf _)

theorem contactCutoffMollify_abs_le {q:ℝ} (hq:0<q) (k:ℕ) {f:V→ℝ}
    {B:ℝ} (hB:∀ x,‖f x‖≤B) (x:V) :
    ‖contactCutoffMollify μ q hq k f x‖≤B := by
  let φ : ContDiffBump (0:V):=contactCutoffBump q hq k
  have h:=norm_integral_le_of_norm_le ((φ.integrable_normed (μ:=μ)).mul_const B)
    (ae_of_all μ fun y=>show ‖(φ.normed μ y)*(f (x-y))‖≤(φ.normed μ y)*B by
      rw [norm_mul,Real.norm_of_nonneg (φ.nonneg_normed _)]
      exact mul_le_mul_of_nonneg_left (hB _) (φ.nonneg_normed _))
  simpa only [contactCutoffMollify,φ,convolution_def,lsmul_apply,smul_eq_mul,
    integral_mul_const,ContDiffBump.integral_normed,one_mul] using h

theorem contactCutoffMollify_derivative {q:ℝ} (hq:0<q) (k:ℕ)
    {f:V→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f) (x w:V) :
    fderiv ℝ (contactCutoffMollify μ q hq k f) x w =
      contactCutoffMollify μ q hq k (fun y=>fderiv ℝ f y w) x := by
  let φ : ContDiffBump (0:V):=contactCutoffBump q hq k
  let F (x y:V):ℝ:=φ.normed μ y*f (x-y)
  let D (y:V):V→L[ℝ]ℝ:=φ.normed μ y • fderiv ℝ f (x-y)
  have hF (z:V):Continuous (F z):=(φ.continuous_normed (μ:=μ)).mul
    (hf.continuous.comp (continuous_const.sub continuous_id))
  have hFI:Integrable (F x) μ:=(hF x).integrable_of_hasCompactSupport
    ((φ.hasCompactSupport_normed (μ:=μ)).mul_right)
  have hD:Measurable D:=(φ.continuous_normed (μ:=μ)).measurable.smul
    ((measurable_fderiv ℝ f).comp (measurable_const.sub measurable_id))
  have hLip:∀ᵐ y ∂μ,∀ z∈(univ:Set V),‖F z y-F x y‖≤φ.normed μ y*(K:ℝ)*‖z-x‖:=ae_of_all μ fun y z _=>by
    unfold F
    rw [←mul_sub, norm_mul, Real.norm_of_nonneg (φ.nonneg_normed _)]
    have h:=hf.norm_sub_le (z-y) (x-y)
    rw [sub_sub_sub_cancel_right] at h
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (φ.nonneg_normed _)
  have hDiff:∀ᵐ y ∂μ,HasFDerivAt (F · y) (D y) x:=by
    filter_upwards [(μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae (hf.ae_differentiableAt (μ:=μ))] with y hy
    have H:=hy.hasFDerivAt.comp x (hasFDerivAt_sub_const y)
    have hH:=H.const_mul (φ.normed μ y)
    simpa [F,D,ContinuousLinearMap.comp_id] using hH
  obtain ⟨hDI,hDer⟩:=hasFDerivAt_integral_of_dominated_loc_of_lip'
    (μ:=μ) (s:=univ) (bound:=fun y=>φ.normed μ y*(K:ℝ)) univ_mem
    (fun z _=>(hF z).aestronglyMeasurable) hFI hD.aestronglyMeasurable hLip
    ((φ.integrable_normed (μ:=μ)).mul_const _) hDiff
  have he:(fun z=>∫ y,F z y ∂μ)=contactCutoffMollify μ q hq k f:=by
    funext z
    rfl
  rw [←he,hDer.fderiv,ContinuousLinearMap.integral_apply hDI]
  rfl

theorem contactCutoffMollify_value_limit {q:ℝ} (hq:0<q) {f:V→ℝ}
    (hf:Continuous f) (x:V) :
    Tendsto (fun k=>contactCutoffMollify μ q hq k f x) atTop (𝓝 (f x)) := by
  apply ContDiffBump.convolution_tendsto_right_of_continuous (μ:=μ) _ hf x
  change Tendsto (fun k:ℕ=>q/((k:ℝ)+1)) atTop (𝓝 0)
  have H:Tendsto (fun k:ℕ=>(1:ℝ)/((k:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [div_eq_mul_inv,one_mul,mul_zero] using (tendsto_const_nhds (x:=q)).mul H

theorem contactCutoffMollify_derivative_ae_limit {q:ℝ} (hq:0<q) {f:V→ℝ}
    {K:ℝ≥0} (hf:LipschitzWith K f) (w:V) :
    ∀ᵐ x ∂μ,Tendsto (fun k=>fderiv ℝ (contactCutoffMollify μ q hq k f) x w) atTop
        (𝓝 (fderiv ℝ f x w)) := by
  let g (x:V):ℝ:=fderiv ℝ f x w
  have hgm:Measurable g:=(ContinuousLinearMap.apply ℝ ℝ w).continuous.measurable.comp (measurable_fderiv ℝ f)
  have hgB:∀ x,‖g x‖≤(K:ℝ)*‖w‖:=fun x=>
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))
  have hg:LocallyIntegrable g μ:=by
    apply locallyIntegrable_iff.mpr
    intro s hs
    exact (integrableOn_const hs.measure_lt_top.ne (C:=(K:ℝ)*‖w‖)).mono'
      hgm.aestronglyMeasurable (ae_of_all _ hgB)
  have hphi:Tendsto (fun k:ℕ=>(contactCutoffBump q hq k:ContDiffBump (0:V)).rOut) atTop (𝓝 0):=by
    change Tendsto (fun k:ℕ=>q/((k:ℝ)+1)) atTop (𝓝 0)
    have H:Tendsto (fun k:ℕ=>(1:ℝ)/((k:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [div_eq_mul_inv,one_mul,mul_zero] using (tendsto_const_nhds (x:=q)).mul H
  have hrat:∀ᶠ k:ℕ in atTop,(contactCutoffBump q hq k:ContDiffBump (0:V)).rOut≤
      2*(contactCutoffBump q hq k:ContDiffBump (0:V)).rIn:=by
    filter_upwards with k
    change q/((k:ℝ)+1)≤2*(q/(2*((k:ℝ)+1)))
    have hden:((k:ℝ)+1)≠0:=by positivity
    field_simp [hden]
    <;> norm_num
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ:=μ) hphi hrat hg] with x hx
  simp_rw [contactCutoffMollify_derivative hq _ hf]
  exact hx

end YauGap.Rotation
