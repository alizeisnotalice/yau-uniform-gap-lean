module
public import YauGap.Hodge.ActualProductTestMainPair
public import YauGap.Normalization.ExceptionalBandSelected
public import YauGap.Spectral.SelectedLiteralBands

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
  YauGap.Resolvent YauGap.Normal YauGap.Frequency YauGap.Normalization YauGap.Intrinsic YauGap.Spectral
variable {n:ℕ}
local notation "V" => LocalAmbient n

def actualProduct_differenceWeight (a b:V→ℝ)(x:V):ℝ:=min 1 |a x-b x|

/-- Actual selected physical J−F value and intrinsic gradient differences. -/
theorem actualProduct_selected_difference {M:ℕ→Set V}{hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM)(hn:0<n):
    let Q:=P.filtered hn
    Tendsto (fun i=>∫x,(Q.a i x-Q.f i x)^2∂Q.area i) atTop (𝓝 0)∧
    Tendsto (fun i=>∫x,‖surfaceGradient (Q.M i) (Q.a i) x-surfaceGradient (Q.M i) (Q.f i) x‖^2∂Q.area i) atTop (𝓝 0):=by
  let S i:=M (P.k i)
  let hS i:=hM (P.k i)
  let t i:=P.σ i/P.κ i
  let ht i:=div_pos (P.hσ i) (P.hκ i)
  let F i:=filterF (hS i) hn (ht i) (P.u i)
  let J i:=filterJ (hS i) hn (ht i) (P.u i)
  let Q:=P.filtered hn
  have hEv:=physicalFilter_scaled_error_tendsto hn S hS t P.κ ht (fun i=>(P.hκ i).le) P.u
    (p:=n+8) (a:=n+9) (b:=n+7) (by omega) P.reflection_zero
  have hEw:=physicalFilter_scaled_error_tendsto hn S hS t P.κ ht (fun i=>(P.hκ i).le) P.u
    (p:=n+8) (a:=n+8) (b:=n+8) (by omega) P.reflection_zero
  have hV := physicalFilters_H1_difference_tendsto hn S hS t P.κ ht P.hκ P.u
    (p:=n+8) (a:=n+9) (b:=n+7) (c:=n+8) (d:=n+8) (by omega) (by omega)
    P.defect_zero P.reflection_zero
  dsimp only
  constructor
  · apply squeeze_zero (fun i=>integral_nonneg fun _=>sq_nonneg _)
      (fun i=>scaled_surface_difference_triangle_sq (hS i) (P.hκ i).le (J i) (F i) (P.u i))
    simpa only[zero_add,mul_zero,J,F,filterJ,filterF,S] using (hEv.add hEw).const_mul 2
  · apply hV.congr
    intro i
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by
      change ‖surfaceGradient (S i) ((J i).difference (F i)).value x‖^2=
        ‖surfaceGradient (S i) (J i).value x-surfaceGradient (S i) (F i).value x‖^2
      dsimp only[SmoothPhysicalTrace.difference]
      congr 1
      unfold surfaceGradient
      rw[gradient_sub_smooth (J i).smooth (F i).smooth,map_sub]

/-- The actual band-weighted difference of two smooth fixed-profile
coefficients tends to zero even without a global gradient bound on f.
This is exactly the use of the manuscript's exceptional band estimate. -/
theorem actualProduct_selected_weighted_band {M:ℕ→Set V}{hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM)(hn:0<n):
    let Q:=P.filtered hn
    Tendsto (fun i=>∫x in {x|Q.f i x∈Icc (1/4:ℝ) 4},
      ‖surfaceGradient (Q.M i) (Q.f i) x‖^2*
        (actualProduct_differenceWeight (Q.a i) (Q.f i) x)^2∂Q.area i) atTop (𝓝 0):=by
  let Q:=P.filtered hn
  obtain ⟨W,hW,hBd⟩:=selectedF_intrinsic_bands P hn
  dsimp only
  rw[Metric.tendsto_nhds]
  intro δ hδ
  let ε:ℝ:=min 1 (Real.sqrt (δ/(4*(W+1))))
  have hε:0<ε:=lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  have hε1:ε≤1:=min_le_left _ _
  have hεS:ε^2≤δ/(4*(W+1)):=by
    have h:=pow_le_pow_left₀ hε.le (min_le_right (1:ℝ) (Real.sqrt (δ/(4*(W+1))))) 2
    rw[Real.sq_sqrt (by positivity)] at h
    exact h
  have hSmall:ε^2*W<δ/2:=by
    have h:=mul_le_mul_of_nonneg_right hεS hW
    have h2:δ/(4*(W+1))*W≤δ/4:=by
      rw[div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : 0<4*(W+1))).2
      nlinarith only[mul_pos hδ (show 0<(1:ℝ) by norm_num)]
    exact (h.trans h2).trans_lt (by linarith)
  have hExc:=P.exceptional_band hn hε
  filter_upwards[hExc.eventually (gt_mem_nhds (show (0:ℝ)<δ/2 by positivity))] with i hExc'
  let S: Set V:={x|Q.f i x∈Icc (1/4:ℝ) 4}
  let B: Set V:={x | ε < |Q.a i x-Q.f i x| }
  let μ:=Q.area i
  let g(x:V):ℝ:=‖surfaceGradient (Q.M i) (Q.f i) x‖^2
  let w(x:V):ℝ:=actualProduct_differenceWeight (Q.a i) (Q.f i) x
  have hgi:Integrable g μ:=by
    exact ((memLp_surfaceGradient (Q.hM i) ((Q.hf i).of_le (by simp))).smul_measure ENNReal.ofReal_ne_top).integrable_norm_pow (by decide)
  have hBmeas:MeasurableSet B:=measurableSet_lt measurable_const (((Q.ha i).continuous.sub (Q.hf i).continuous).abs.measurable)
  have hSmeas:MeasurableSet S:=(Q.hf i).continuous.measurable isClosed_Icc.measurableSet
  have hw:∀x,0≤w x∧w x≤1:=fun x=>⟨le_min zero_le_one (abs_nonneg _),min_le_left _ _⟩
  have hwm:Measurable w:=measurable_const.min (((Q.ha i).continuous.sub (Q.hf i).continuous).abs.measurable)
  have hi:Integrable (fun x=>g x*(w x)^2) (μ.restrict S):=by
    apply hgi.restrict.mono' (hgi.aestronglyMeasurable.mono_measure Measure.restrict_le_self |>.mul (hwm.pow_const 2).aestronglyMeasurable)
    filter_upwards with x
    rw[Real.norm_eq_abs,abs_of_nonneg (by dsimp[g];positivity)]
    exact mul_le_of_le_one_right (by dsimp[g];positivity) (pow_le_one₀ (hw x).1 (hw x).2)
  have hi₁:Integrable (fun x=>ε^2*g x) (μ.restrict S):=hgi.restrict.const_mul _
  have hi₂:Integrable (B.indicator g) (μ.restrict S):=hgi.restrict.indicator hBmeas
  have hbound:(∫x in S,g x*w x^2∂μ)≤ε^2*(∫x in S,g x∂μ)+(∫x in S∩B,g x∂μ):=by
    have hE:(∫x,B.indicator g x∂μ.restrict S)=∫x in S∩B,g x∂μ:=by
      rw[integral_indicator hBmeas,Measure.restrict_restrict hBmeas,inter_comm B S]
    rw[←integral_const_mul,←hE,←integral_add hi₁ hi₂]
    apply integral_mono_ae hi (hi₁.add hi₂)
    filter_upwards with x
    change g x*w x^2≤ε^2*g x+B.indicator g x
    by_cases hx:x∈B
    · rw[indicator_of_mem hx]
      exact (mul_le_of_le_one_right (show 0≤g x by dsimp[g];positivity)
        (pow_le_one₀ (hw x).1 (hw x).2)).trans (le_add_of_nonneg_left (by dsimp[g];positivity))
    · rw[indicator_of_notMem hx,add_zero]
      have hwe:w x≤ε:=(min_le_right _ _).trans (le_of_not_gt hx)
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hw x).1 hwe _) (show 0≤g x by dsimp[g];positivity)).trans_eq (mul_comm _ _)
  have he:(∫x in S∩B,g x∂μ)<δ/2:=by
    have hh:S∩B={x | 1/4≤Q.f i x ∧ Q.f i x≤4 ∧ ε < |Q.a i x-Q.f i x|}:=by
      ext x; simp only[S,B,Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_Icc,and_assoc]
    rw[hh]
    exact hExc' 
  have hVal:(∫x in S,g x*w x^2∂μ)<δ:=
    hbound.trans_lt (by linarith only[hSmall,he,mul_le_mul_of_nonneg_left (hBd i).2 (sq_nonneg ε)])
  change dist (∫x in S,g x*w x^2∂μ) 0<δ
  rw[Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _=>by dsimp[g];positivity)]
  exact hVal

end YauGap.Hodge
