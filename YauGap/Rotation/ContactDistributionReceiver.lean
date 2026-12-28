module

public import YauGap.Rotation.ContactDistributionDifference

/-! A finite nonnegative constant-direction decomposition is compatible
with touching upper supports. We use clipped positive excess (dominated
convergence) rather than assuming that the Hessian of the minimum is a
function. Negative singular curvature is automatically retained. -/

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function
open scoped Topology ContDiff BigOperators
namespace YauGap.Rotation

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ:Measure E} [μ.IsAddHaarMeasure]
  {ι:Type*} [Fintype ι]

def weightedCentralDiff (u:E→ℝ) (v:ι→E) (φ:ι→E→ℝ) (h:ℝ) (x:E) : ℝ :=
  ∑ i, φ i x*centralDiff u h (v i) x

theorem weightedCentralDiff_integrable {u:E→ℝ} (hu:Continuous u)
    {φ:ι→E→ℝ} (hφ:∀ i, Continuous (φ i)) (hφc:∀ i,HasCompactSupport (φ i))
    (v:ι→E) (h:ℝ) :
    Integrable (weightedCentralDiff u v φ h) μ := by
  unfold weightedCentralDiff
  apply integrable_finsetSum
  intro i _
  apply Continuous.integrable_of_hasCompactSupport
  · exact (hφ i).mul (by unfold centralDiff;fun_prop)
  · exact (hφc i).mul_right

theorem weightedCentralDiff_test_limit {u:E→ℝ} (hu:Continuous u)
    {φ:ι→E→ℝ} (hφ:∀ i, ContDiff ℝ ∞ (φ i)) (hφc:∀ i,HasCompactSupport (φ i))
    (v:ι→E) :
    Tendsto (fun k=>∫ x,weightedCentralDiff u v φ (contactStep k) x ∂μ) atTop
      (𝓝 (∑ i,∫ x,u x*iteratedFDeriv ℝ 2 (φ i) x ![v i,v i] ∂μ)) := by
  have H (k:ℕ) :
      (∫ x,weightedCentralDiff u v φ (contactStep k) x ∂μ)=
        ∑ i, ∫ x,u x*centralDiff (φ i) (contactStep k) (v i) x ∂μ := by
    unfold weightedCentralDiff
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      simpa only [mul_comm (φ i _)] using centralDiff_test_swap (μ:=μ) hu (hφ i).continuous (hφc i) (contactStep k) (v i)
    · intro i hi
      apply Continuous.integrable_of_hasCompactSupport
      · exact (hφ i).continuous.mul (by unfold centralDiff;fun_prop)
      · exact (hφc i).mul_right
  simp_rw [H]
  exact tendsto_finsetSum _ (fun i _=>centralDiff_test_integral_tendsto (μ:=μ) hu (hφ i) (hφc i) (v i))

/-- Smooth upper support at one point controls all the selected
constant directions simultaneously. The same support is used for the
sum, which is crucial for a trace (not separate Hessian entry bounds). -/
theorem weightedCentralDiff_le_touching {u F:E→ℝ} {x:E}
    (he:F x=u x) (hlocal:∀ᶠ y in 𝓝 x,u y≤F y)
    (v:ι→E) (a:ι→ℝ) (ha:∀ i,0≤a i) :
    ∀ᶠ k in atTop,
      (∑ i,a i*centralDiff u (contactStep k) (v i) x)≤
      ∑ i,a i*centralDiff F (contactStep k) (v i) x := by
  have hk:Tendsto contactStep atTop (𝓝 (0:ℝ)) :=
    contactStep_tendsto.mono_right nhdsWithin_le_nhds
  have h1 (i:ι):Tendsto (fun k:ℕ=>x+contactStep k•v i) atTop (𝓝 x) := by
    simpa only [zero_smul,add_zero] using
      (tendsto_const_nhds.add (hk.smul_const (v i)))
  have h2 (i:ι):Tendsto (fun k:ℕ=>x-contactStep k•v i) atTop (𝓝 x) := by
    simpa only [zero_smul,sub_zero] using
      (tendsto_const_nhds.sub (hk.smul_const (v i)))
  have hp:∀ᶠ k in atTop,∀ i,u (x+contactStep k•v i)≤F (x+contactStep k•v i) ∧
       u (x-contactStep k•v i)≤F (x-contactStep k•v i) := by
    exact (eventually_all.mpr (fun i=>(h1 i).eventually hlocal |>.and ((h2 i).eventually hlocal)))
  filter_upwards [hp] with k hk
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (ha i)
  unfold centralDiff
  rw [he]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (add_le_add (hk i).1 (hk i).2) _)
    (sq_nonneg _)

theorem weightedCentralDiff_touching_limit {u F:E→ℝ} {x:E}
    (he:F x=u x) (hlocal:∀ᶠ y in 𝓝 x,u y≤F y)
    (hF:ContDiff ℝ 2 F)
    (v:ι→E) (a:ι→ℝ) (ha:∀ i,0≤a i) {g:ℝ}
    (hg:∑ i,a i*iteratedFDeriv ℝ 2 F x ![v i,v i]≤g) :
    Tendsto (fun k=>max 0 ((∑ i,a i*centralDiff u (contactStep k) (v i) x)-g)) atTop (𝓝 0) := by
  have hf:Tendsto (fun k=>∑ i,a i*centralDiff F (contactStep k) (v i) x) atTop
      (𝓝 (∑ i,a i*iteratedFDeriv ℝ 2 F x ![v i,v i])) :=
    tendsto_finsetSum _ (fun i _=>tendsto_const_nhds.mul
      ((centralDiff_tendsto hF x (v i)).comp contactStep_tendsto))
  have hmax:Tendsto (fun k=>max 0 ((∑ i,a i*centralDiff F (contactStep k) (v i) x)-g)) atTop (𝓝 0) := by
    have H:=(tendsto_const_nhds (x:=(0:ℝ))).max (hf.sub (tendsto_const_nhds (x:=g)))
    simpa only [max_eq_left (sub_nonpos.mpr hg)] using H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmax
  · exact Eventually.of_forall fun _=>le_max_left _ _
  · filter_upwards [weightedCentralDiff_le_touching (u:=u) (F:=F) he hlocal v a ha] with k hk
    exact max_le_max le_rfl (sub_le_sub_right hk g)

/-- Distributional upper Hessian inequality for smooth nonnegative
test weights and actual pointwise touching supports. An upper envelope
suffices; no lower bound on second differences is imposed. This is the
variable-coefficient receiver needed for the weighted distance. -/
theorem weightedDistribution_of_touching {u g B:E→ℝ}
    (hu:Continuous u) (hg:Integrable g μ) (hB:Integrable B μ)
    {φ:ι→E→ℝ} (hφ:∀ i,ContDiff ℝ ∞ (φ i))
    (hφc:∀ i,HasCompactSupport (φ i)) (hφ0:∀ i x,0≤φ i x) (v:ι→E)
    (hupper:∀ k,∀ᵐ x ∂μ,weightedCentralDiff u v φ (contactStep k) x≤B x)
    (htouch:∀ᵐ x ∂μ,∃ F:E→ℝ,ContDiff ℝ 2 F ∧ F x=u x ∧
      (∀ᶠ y in 𝓝 x,u y≤F y) ∧
       ∑ i,φ i x*iteratedFDeriv ℝ 2 F x ![v i,v i]≤g x) :
    (∑ i,∫ x,u x*iteratedFDeriv ℝ 2 (φ i) x ![v i,v i] ∂μ)≤∫ x,g x ∂μ := by
  let d (k:ℕ) := weightedCentralDiff u v φ (contactStep k)
  let excess (k:ℕ) x:=max 0 (d k x-g x)
  have hdi (k:ℕ):Integrable (d k) μ:=
    weightedCentralDiff_integrable hu (fun i=>(hφ i).continuous) hφc v _
  have hei (k:ℕ):Integrable (excess k) μ:=
    (integrable_zero _ _ _).sup ((hdi k).sub hg)
  have hlimExcess:Tendsto (fun k=>∫ x,excess k x ∂μ) atTop (𝓝 0) := by
    rw [←integral_zero]
    apply tendsto_integral_of_dominated_convergence (fun x=>|B x|+|g x|)
    · intro k;exact (hei k).aestronglyMeasurable
    · exact hB.abs.add hg.abs
    · intro k
      filter_upwards [hupper k] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
      apply max_le (add_nonneg (abs_nonneg _) (abs_nonneg _))
      linarith only [hx,le_abs_self (B x),neg_le_abs (g x)]
    · filter_upwards [htouch] with x hx
      obtain ⟨F,hF,he,hlocal,hD⟩:=hx
      exact weightedCentralDiff_touching_limit he hlocal hF v (fun i=>φ i x)
        (fun i=>hφ0 i x) hD
  have hinteg (k:ℕ): (∫ x,d k x ∂μ)≤(∫ x,g x ∂μ)+∫ x,excess k x ∂μ := by
    rw [←integral_add hg (hei k)]
    apply integral_mono_ae (hdi k) (hg.add (hei k))
    filter_upwards with x
    exact le_add_of_sub_left_le (le_max_right 0 (d k x-g x))
  have hDlim:=weightedCentralDiff_test_limit (μ:=μ) hu hφ hφc v
  exact le_of_tendsto_of_tendsto hDlim (by simpa using tendsto_const_nhds.add hlimExcess)
    (Eventually.of_forall hinteg)

/-- Distributional upper Hessian inequality for smooth nonnegative
test weights and actual pointwise touching supports. An upper envelope
suffices; no lower bound on second differences is imposed. This is the
variable-coefficient receiver needed for the weighted distance. -/
theorem weightedDistribution_of_touching_or_zero {u g B:E→ℝ}
    (hu:Continuous u) (hg:Integrable g μ) (hB:Integrable B μ)
    {φ:ι→E→ℝ} (hφ:∀ i,ContDiff ℝ ∞ (φ i))
    (hφc:∀ i,HasCompactSupport (φ i)) (hφ0:∀ i x,0≤φ i x) (v:ι→E)
    (hupper:∀ k,∀ᵐ x ∂μ,weightedCentralDiff u v φ (contactStep k) x≤B x)
    (htouch:∀ᵐ x ∂μ,((∀ i,φ i x=0) ∧ 0≤g x) ∨
      ∃ F:E→ℝ,ContDiff ℝ 2 F ∧ F x=u x ∧
      (∀ᶠ y in 𝓝 x,u y≤F y) ∧
       ∑ i,φ i x*iteratedFDeriv ℝ 2 F x ![v i,v i]≤g x) :
    (∑ i,∫ x,u x*iteratedFDeriv ℝ 2 (φ i) x ![v i,v i] ∂μ)≤∫ x,g x ∂μ := by
  let d (k:ℕ) := weightedCentralDiff u v φ (contactStep k)
  let excess (k:ℕ) x:=max 0 (d k x-g x)
  have hdi (k:ℕ):Integrable (d k) μ:=
    weightedCentralDiff_integrable hu (fun i=>(hφ i).continuous) hφc v _
  have hei (k:ℕ):Integrable (excess k) μ:=
    (integrable_zero _ _ _).sup ((hdi k).sub hg)
  have hlimExcess:Tendsto (fun k=>∫ x,excess k x ∂μ) atTop (𝓝 0) := by
    rw [←integral_zero]
    apply tendsto_integral_of_dominated_convergence (fun x=>|B x|+|g x|)
    · intro k;exact (hei k).aestronglyMeasurable
    · exact hB.abs.add hg.abs
    · intro k
      filter_upwards [hupper k] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
      apply max_le (add_nonneg (abs_nonneg _) (abs_nonneg _))
      linarith only [hx,le_abs_self (B x),neg_le_abs (g x)]
    · filter_upwards [htouch] with x hx
      rcases hx with ⟨hz,hg0⟩|⟨F,hF,he,hlocal,hD⟩
      · have H:(fun k=>excess k x)=fun _=>0:=by
          funext k
          simpa [excess,d,weightedCentralDiff,hz] using hg0
        rw [H]
        exact tendsto_const_nhds
      · exact weightedCentralDiff_touching_limit he hlocal hF v (fun i=>φ i x)
          (fun i=>hφ0 i x) hD
  have hinteg (k:ℕ): (∫ x,d k x ∂μ)≤(∫ x,g x ∂μ)+∫ x,excess k x ∂μ := by
    rw [←integral_add hg (hei k)]
    apply integral_mono_ae (hdi k) (hg.add (hei k))
    filter_upwards with x
    exact le_add_of_sub_left_le (le_max_right 0 (d k x-g x))
  have hDlim:=weightedCentralDiff_test_limit (μ:=μ) hu hφ hφc v
  exact le_of_tendsto_of_tendsto hDlim (by simpa using tendsto_const_nhds.add hlimExcess)
    (Eventually.of_forall hinteg)

end YauGap.Rotation
