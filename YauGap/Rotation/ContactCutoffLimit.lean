module
public import YauGap.Rotation.ContactChartLocalize

/-! Passing actual local weak contact tests from smooth cutoffs to
Lipschitz ones. The common support buffer is compact and all true
gradient factors converge almost everywhere with a uniform bound. -/
@[expose] public noncomputable section
open Set Filter Function MeasureTheory Metric YauGap Geometry Matrix
open scoped Topology ContDiff BigOperators NNReal Matrix Pointwise
namespace YauGap.Rotation
variable {n:ℕ} {A:E n→Matrix (Fin n) (Fin n) ℝ} {u ψ b:E n→ℝ}
  {K U:Set (E n)} {Kψ Ku:ℝ≥0}

theorem bounded_test_mul_limit {g:E n→ℝ} (hg:Integrable g volume)
    {f:ℕ→E n→ℝ} {f₀:E n→ℝ}
    (hf:∀ k,Measurable (f k)) (hL:∀ᵐ x ∂volume,Tendsto (fun k=>f k x) atTop (𝓝 (f₀ x)))
    {B:ℝ} (hB:∀ k x,‖f k x‖≤B) :
    Tendsto (fun k=>∫ x,f k x*g x) atTop (𝓝 (∫ x,f₀ x*g x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x=>B*‖g x‖)
  · intro k;exact ((hf k).aestronglyMeasurable.mul hg.aestronglyMeasurable)
  · exact hg.norm.const_mul B
  · intro k;filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB k x) (norm_nonneg _)
  · filter_upwards [hL] with x hx
    exact hx.mul tendsto_const_nhds

theorem compact_metric_coefficient_integrable (hK:IsCompact K)
    (hA:∀ i j,ContinuousOn (fun x=>A x i j) K)
    (hu:LipschitzWith Ku u) (i j:Fin n) :
    Integrable (fun x=>K.indicator (fun y=>A y i j*coordD u y j) x) := by
  have hI:Integrable (K.indicator (fun x=>A x i j)) :=
    (integrable_indicator_iff hK.measurableSet).mpr ((hA i j).integrableOn_compact hK)
  have H:=lipschitz_fderiv_mul_integrable hu hI (coordinateVector j)
  convert H using 1
  funext x
  by_cases hx:x∈K
  · simp [Set.indicator_of_mem,hx,coordD,mul_comm]
  · simp [Set.indicator_of_notMem,hx]

theorem metricFlux_cutoff_integral_limit {q:ℝ} (hq:0<q)
    (hK:IsCompact K) (hA:∀ i j,ContinuousOn (fun x=>A x i j) K)
    (hu:LipschitzWith Ku u) (hψ:LipschitzWith Kψ ψ) (hc:HasCompactSupport ψ)
    (hBuf:closedBall (0:E n) q+tsupport ψ⊆K) :
    Tendsto (fun k=>∫ x,metricFlux A (contactCutoffMollify volume q hq k ψ) u x) atTop
      (𝓝 (∫ x,metricFlux A ψ u x)) := by
  let φ (k:ℕ):=contactCutoffMollify volume q hq k ψ
  let g (i j:Fin n) (x:E n):ℝ:=K.indicator (fun y=>A y i j*coordD u y j) x
  have hI (i j:Fin n):Integrable (g i j) :=compact_metric_coefficient_integrable hK hA hu i j
  have hS:tsupport ψ⊆K:=fun x hx=>hBuf ⟨0,mem_closedBall_self hq.le,x,hx,zero_add _⟩
  have hSk (k:ℕ):tsupport (φ k)⊆K:=(contactCutoffMollify_support (μ:=volume) hq k hc).trans hBuf
  have hdMeas (f:E n→ℝ) (i:Fin n):Measurable (fun x=>coordD f x i):=
    (ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)).continuous.measurable.comp (measurable_fderiv ℝ f)
  have hBound (k:ℕ) (i:Fin n) (x:E n):‖coordD (φ k) x i‖≤(Kψ:ℝ)*‖coordinateVector i‖:=by
    unfold coordD φ
    rw [contactCutoffMollify_derivative hq k hψ]
    exact contactCutoffMollify_abs_le hq k
      (fun y=>(ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hψ) (norm_nonneg _))) x
  have hlim (i j:Fin n):Tendsto (fun k=>∫ x,coordD (φ k) x i*g i j x) atTop
      (𝓝 (∫ x,coordD ψ x i*g i j x)):=
    bounded_test_mul_limit (hI i j) (fun k=>hdMeas (φ k) i)
      (contactCutoffMollify_derivative_ae_limit (μ:=volume) hq hψ (coordinateVector i))
      (fun k x=>hBound k i x)
  have hEq (f:E n→ℝ) (hs:tsupport f⊆K) :
      metricFlux A f u=fun x=>∑ j,∑ i,coordD f x i*g i j x := by
    funext x
    by_cases hx:x∈K
    · unfold metricFlux
      simp only [Finset.mul_sum,g,indicator_of_mem hx]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    · have h0:fderiv ℝ f x=0:=fderiv_of_notMem_tsupport ℝ (fun h=>hx (hs h))
      simp [metricFlux,coordD,h0,g,indicator_of_notMem hx]
  have hInt (f:E n→ℝ) {Kf:ℝ≥0} (hf:LipschitzWith Kf f) :
      ∀ i j,Integrable (fun x=>coordD f x i*g i j x):=fun i j=>lipschitz_fderiv_mul_integrable hf (hI i j) _
  have hIntk (k:ℕ) (i j:Fin n):Integrable (fun x=>coordD (φ k) x i*g i j x):=by
    apply (hI i j).bdd_mul (hdMeas (φ k) i).aestronglyMeasurable
    exact ae_of_all _ (hBound k i)
  have he (k:ℕ):(∫ x,metricFlux A (φ k) u x)=∑ j,∑ i,∫ x,coordD (φ k) x i*g i j x :=by
    rw [hEq _ (hSk k),integral_finsetSum _ (fun j _=>integrable_finsetSum _ (fun i _=>hIntk k i j))]
    apply Finset.sum_congr rfl
    intro j _
    exact integral_finsetSum _ (fun i _=>hIntk k i j)
  have he₀:(∫ x,metricFlux A ψ u x)=∑ j,∑ i,∫ x,coordD ψ x i*g i j x:=by
    rw [hEq _ hS,integral_finsetSum _ (fun j _=>integrable_finsetSum _ (fun i _=>hInt ψ hψ i j))]
    apply Finset.sum_congr rfl
    intro j _
    exact integral_finsetSum _ (fun i _=>hInt ψ hψ i j)
  change Tendsto (fun k=>∫ x,metricFlux A (φ k) u x) atTop _
  simp_rw [he,he₀]
  exact tendsto_finsetSum _ (fun j _=>tendsto_finsetSum _ (fun i _=>hlim i j))

theorem rhs_cutoff_integral_limit {q:ℝ} (hq:0<q)
    (hK:IsCompact K) (hb:IntegrableOn b K) (hψ:LipschitzWith Kψ ψ) (hc:HasCompactSupport ψ)
    (hBuf:closedBall (0:E n) q+tsupport ψ⊆K) :
    Tendsto (fun k=>∫ x,contactCutoffMollify volume q hq k ψ x*b x) atTop
      (𝓝 (∫ x,ψ x*b x)) := by
  have hI:Integrable (K.indicator b):=(integrable_indicator_iff hK.measurableSet).mpr hb
  obtain ⟨B,hB⟩:=hc.exists_bound_of_continuous hψ.continuous
  let φ (k:ℕ):=contactCutoffMollify volume q hq k ψ
  have hlim:=bounded_test_mul_limit hI
    (fun k=>(contactCutoffMollify_smooth (μ:=volume) hq k hψ.continuous).continuous.measurable)
    (ae_of_all volume (contactCutoffMollify_value_limit (μ:=volume) hq hψ.continuous))
    (fun k x=>contactCutoffMollify_abs_le (μ:=volume) hq k hB x)
  have hEq (f:E n→ℝ) (hs:tsupport f⊆K):(fun x=>f x*K.indicator b x)=fun x=>f x*b x:=by
    funext x
    by_cases hx:x∈K
    · simp [indicator_of_mem hx]
    · have h0:f x=0:=notMem_support.mp fun h=>hx (hs (subset_tsupport _ h))
      simp [h0]
  have he (k:ℕ):(fun x=>φ k x*K.indicator b x)=fun x=>φ k x*b x:=
    hEq _ ((contactCutoffMollify_support (μ:=volume) hq k hc).trans hBuf)
  have he₀:=hEq ψ (fun x hx=>hBuf ⟨0,mem_closedBall_self hq.le,x,hx,zero_add _⟩)
  change Tendsto (fun k=>∫ x,φ k x*K.indicator b x) atTop (𝓝 (∫ x,ψ x*K.indicator b x)) at hlim
  simp_rw [he,he₀] at hlim
  exact hlim

/-- Smooth weak tests extend to genuine Lipschitz nonnegative tests
with support in a fixed compact buffer. -/
theorem weakMetric_lipschitz_test {q:ℝ} (hq:0<q)
    (hK:IsCompact K) (hA:∀ i j,ContinuousOn (fun x=>A x i j) K)
    (hu:LipschitzWith Ku u) (hb:IntegrableOn b K)
    (hψ:LipschitzWith Kψ ψ) (hc:HasCompactSupport ψ) (hp:∀ x,0≤ψ x)
    (hBuf:closedBall (0:E n) q+tsupport ψ⊆K)
    (hWeak:∀ φ:E n→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      tsupport φ⊆K→(∀ x,0≤φ x)→
        -(∫ x,metricFlux A φ u x)≤∫ x,φ x*b x) :
    -(∫ x,metricFlux A ψ u x)≤∫ x,ψ x*b x := by
  apply le_of_tendsto_of_tendsto
      (metricFlux_cutoff_integral_limit hq hK hA hu hψ hc hBuf).neg
      (rhs_cutoff_integral_limit hq hK hb hψ hc hBuf)
  filter_upwards with k
  exact hWeak _ (contactCutoffMollify_smooth hq k hψ.continuous)
    (contactCutoffMollify_compact hq k hc) ((contactCutoffMollify_support hq k hc).trans hBuf)
    (contactCutoffMollify_nonneg hq k hp)

end YauGap.Rotation
