module

public import YauGap.Rotation.ContactCentralDifference
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Thickening

/-! Transfer a true central difference to its compactly supported test.
No derivatives of the minimum or second-order differentiability assumed. -/

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Metric Set Filter Function
open scoped Topology ContDiff
namespace YauGap.Rotation

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ:Measure E} [μ.IsAddHaarMeasure]

private theorem shifted_test_integrable {u ψ:E→ℝ} (hu:Continuous u)
    (hψ:Continuous ψ) (hc:HasCompactSupport ψ) (a:E) :
    Integrable (fun x=>u (x+a)*ψ x) μ :=
  (hu.comp (continuous_add_const _)|>.mul hψ).integrable_of_hasCompactSupport hc.mul_left

private theorem test_shifted_integrable {u ψ:E→ℝ} (hu:Continuous u)
    (hψ:Continuous ψ) (hc:HasCompactSupport ψ) (a:E) :
    Integrable (fun x=>u x*ψ (x+a)) μ :=
  (hu.mul (hψ.comp (continuous_add_const _))).integrable_of_hasCompactSupport
    (hc.comp_homeomorph (Homeomorph.addRight a)).mul_left

theorem shift_test_pairing {u ψ:E→ℝ} (μ:Measure E) [μ.IsAddHaarMeasure] (a:E) :
    (∫ x,u (x+a)*ψ x ∂μ) = ∫ x,u x*ψ (x-a) ∂μ := by
  calc
    _ = ∫ x, (fun y=>u (y+a)*ψ y) (x+(-a)) ∂μ :=
      (integral_add_right_eq_self _ (-a)).symm
    _ = _ := by congr 1;funext x;simp [sub_eq_add_neg,add_assoc]

theorem centralDiff_test_swap {u ψ:E→ℝ} (hu:Continuous u)
    (hψ:Continuous ψ) (hc:HasCompactSupport ψ) (h:ℝ) (v:E) :
    (∫ x,centralDiff u h v x*ψ x ∂μ) =
      ∫ x,u x*centralDiff ψ h v x ∂μ := by
  have h0:=shifted_test_integrable (μ:=μ) hu hψ hc 0
  simp only [add_zero] at h0
  have h1:=shifted_test_integrable (μ:=μ) hu hψ hc (h•v)
  have h2:=shifted_test_integrable (μ:=μ) hu hψ hc (-(h•v))
  have h3:=test_shifted_integrable (μ:=μ) hu hψ hc (h•v)
  have h4:=test_shifted_integrable (μ:=μ) hu hψ hc (-(h•v))
  simp only [←sub_eq_add_neg] at h2 h4
  have hp:(fun x=>centralDiff u h v x*ψ x)=fun x=>(u (x+h•v)*ψ x+u (x-h•v)*ψ x-2*(u x*ψ x))/h^2:=by
    funext x;unfold centralDiff;ring
  have hm:(fun x=>u x*centralDiff ψ h v x)=fun x=>(u x*ψ (x+h•v)+u x*ψ (x-h•v)-2*(u x*ψ x))/h^2:=by
    funext x;unfold centralDiff;ring
  have hpI:Integrable (fun x=>u (x+h•v)*ψ x+u (x-h•v)*ψ x) μ:=h1.add h2
  have hmI:Integrable (fun x=>u x*ψ (x+h•v)+u x*ψ (x-h•v)) μ:=h3.add h4
  rw [hp,hm,integral_div,integral_div,integral_sub hpI (h0.const_mul 2),
    integral_sub hmI (h0.const_mul 2),integral_add h1 h2,integral_add h3 h4]
  rw [shift_test_pairing μ (h•v)]
  have hs: (∫ x,u (x-h•v)*ψ x ∂μ) = ∫ x,u x*ψ (x+h•v) ∂μ := by
    simpa [sub_eq_add_neg] using shift_test_pairing (u:=u) (ψ:=ψ) μ (-(h•v))
  rw [hs]
  ring

/-- Fixed sequence of actual positive step sizes. -/
def contactStep (k:ℕ) : ℝ := 1/((k:ℝ)+1)

theorem contactStep_pos (k:ℕ) : 0<contactStep k := by unfold contactStep;positivity
theorem contactStep_le_one (k:ℕ) : contactStep k≤1 := by
  unfold contactStep
  apply (div_le_iff₀ (by positivity)).2
  norm_num

theorem contactStep_tendsto : Tendsto contactStep atTop (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,Eventually.of_forall fun k=>contactStep_pos k⟩
  unfold contactStep
  have h: Tendsto (fun k:ℕ=>(k:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp h

theorem centralDiff_test_integral_tendsto {u ψ:E→ℝ} (hu:Continuous u)
    (hψ:ContDiff ℝ ∞ ψ) (hc:HasCompactSupport ψ) (v:E) :
    Tendsto (fun k=>∫ x,u x*centralDiff ψ (contactStep k) v x ∂μ) atTop
      (𝓝 (∫ x,u x*iteratedFDeriv ℝ 2 ψ x ![v,v] ∂μ)) := by
  let z (x:E):ℝ:=iteratedFDeriv ℝ 2 ψ x ![v,v]
  have hzC:Continuous z:=by
    have H:=hψ.continuous_iteratedFDeriv (m:=2) (by simp)
    fun_prop
  have hzSupp:HasCompactSupport z := by
    apply HasCompactSupport.intro hc
    intro x hx
    have H:iteratedFDeriv ℝ 2 ψ x=0:=
      notMem_support.mp (fun hs=>hx (support_iteratedFDeriv_subset 2 hs))
    simp [z,H]
  obtain ⟨C,hC⟩:=hzSupp.exists_bound_of_continuous hzC
  let K:=cthickening ‖v‖ (tsupport ψ)
  have hK:IsCompact K:=hc.cthickening
  let bound:=K.indicator (fun x=>‖u x‖*max C 0)
  have hbi:Integrable bound μ:=
    (((hu.norm.mul continuous_const).continuousOn).integrableOn_compact hK).integrable_indicator hK.measurableSet
  apply tendsto_integral_of_dominated_convergence bound
  · intro k
    exact ((hu.mul (by unfold centralDiff;fun_prop)).aestronglyMeasurable)
  · exact hbi
  · intro k
    filter_upwards with x
    by_cases hx:x∈K
    · rw [show bound x=‖u x‖*max C 0 from indicator_of_mem hx _,
          norm_mul,Real.norm_eq_abs (centralDiff ψ (contactStep k) v x)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (centralDiff_abs_le (hψ.of_le (by simp)) x v (contactStep_pos k) ?_).trans
         (le_max_left _ _)
      intro s hs
      simpa [z,Real.norm_eq_abs] using hC (x+s•v)
    · have hZero (a:E) (ha:‖a‖≤‖v‖) : ψ (x+a)=0 := by
        rw [←Function.notMem_support]
        intro h
        apply hx
        apply mem_cthickening_of_dist_le _ _ _ _ (subset_tsupport _ h)
        rw [dist_eq_norm,sub_add_cancel_left,norm_neg]
        exact ha
      have h1:=hZero (contactStep k•v) (by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (contactStep_pos k)]
        exact mul_le_of_le_one_left (norm_nonneg _) (contactStep_le_one k))
      have h2:=hZero (-(contactStep k•v)) (by
        rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (contactStep_pos k)]
        exact mul_le_of_le_one_left (norm_nonneg _) (contactStep_le_one k))
      have h0:=hZero 0 (by simp)
      rw [add_zero] at h0
      simp [bound,indicator_of_notMem hx,centralDiff,sub_eq_add_neg,h1,h2,h0]
  · filter_upwards with x
    exact tendsto_const_nhds.mul
      ((centralDiff_tendsto (hψ.of_le (by simp)) x v).comp contactStep_tendsto)

end YauGap.Rotation
