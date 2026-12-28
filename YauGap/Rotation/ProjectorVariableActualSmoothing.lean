module

public import YauGap.Rotation.ProjectorTraceDiscarded
public import YauGap.Rotation.ProjectorEuclideanMollifier
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric ContinuousLinearMap
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical Convolution Pointwise

namespace YauGap.Rotation

variable {E W:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- The exact mollification defining the local supremum budget is genuinely
smooth and enlarges support by precisely the smoothing radius. -/
theorem projectorVariable_localConvolution_smooth_support {φ:E → ℝ} (hφ:ContDiff ℝ ∞ φ)
    (hSupp:Function.support φ⊆closedBall 0 1) {s:ℝ} (hs:0<s) {Y:E → W}
    (hY:Continuous Y) (hYC:HasCompactSupport Y) :
    ContDiff ℝ ∞ (projectorLocalConvolution φ s Y) ∧
    tsupport (projectorLocalConvolution φ s Y)⊆closedBall (0:E) s+tsupport Y := by
  let K (x:E):ℝ:=(s^Module.finrank ℝ E)⁻¹*φ (s⁻¹•x)
  have hK:ContDiff ℝ ∞ K:=contDiff_const.mul (hφ.comp (contDiff_const.smul contDiff_id))
  have hKSupp:Function.support K⊆closedBall 0 s:=by
    intro q hq
    by_contra hn
    have he:s⁻¹•q∉closedBall (0:E) 1:=by
      intro h
      have hq':‖s⁻¹•q‖≤1:=by simpa only [mem_closedBall,dist_zero_right] using h
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)] at hq'
      have : ‖q‖≤s:=by
        have h:=mul_le_mul_of_nonneg_left hq' hs.le
        rw [←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul,mul_one] at h
        exact h
      exact hn (by simpa only [mem_closedBall,dist_zero_right])
    exact (Function.mem_support.mp hq) (by
      have h:=Function.notMem_support.mp (fun hp=>he (hSupp hp))
      simp [K,h])
  have hKC:HasCompactSupport K:=(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    (closure_minimal hKSupp isClosed_closedBall)
  have hEq:projectorLocalConvolution φ s Y=K ⋆[lsmul ℝ ℝ,volume] Y:=by
    funext x
    rw [convolution_lsmul_swap]
    unfold projectorLocalConvolution
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hz':x-z∉closedBall (0:E) s:=by
      rw [mem_closedBall,dist_zero_right,norm_sub_rev x z]
      exact fun h=>hz (mem_closedBall.mpr (by rwa [dist_eq_norm]))
    exact (show K (x-z) • Y z=0 from by rw [Function.notMem_support.mp (fun h=>hz' (hKSupp h)),zero_smul])
  rw [hEq]
  refine ⟨hKC.contDiff_convolution_left (lsmul ℝ ℝ) hK hY.locallyIntegrable,?_⟩
  apply closure_minimal _ ((isCompact_closedBall _ _).add hYC.isCompact).isClosed
  exact (support_convolution_subset (lsmul ℝ ℝ)).trans (add_subset_add hKSupp (subset_tsupport _))

/-- A single genuine Euclidean smoothing works simultaneously for the
L²/derivative, discarded-trace, and retained local supremum estimates. -/
theorem projectorVariable_euclidean_smoothing (n:ℕ) (hd:Module.finrank ℝ E=n+1)
    {μ:Measure E} [SFinite μ] {σ r ε:ℝ} (hσ:0≤σ) (hr:0<r) (hε:0<ε) (hε1:ε≤1)
    (hGrowth:∀ s,0<s → s≤r → ∀ z,μ (closedBall z s)≤ENNReal.ofReal ((σ/r)*s^n))
    {Y:E → W} (hY:ContDiff ℝ ∞ Y) (hYC:HasCompactSupport Y) :
    let Z:=projectorLocalConvolution ((projectorSmoothingBump E).normed volume) (ε*r) Y
    ContDiff ℝ ∞ Z ∧
    tsupport Z⊆closedBall (0:E) (ε*r)+tsupport Y ∧
    (∫ q,‖Z q‖^2)≤∫ q,‖Y q‖^2 ∧
    (∫ q,‖fderiv ℝ Z q‖^2)≤∫ q,‖fderiv ℝ Y q‖^2 ∧
    (∫⁻ q,ENNReal.ofReal (‖Z q-Y q‖^2)∂μ)≤
      ENNReal.ofReal (34*ε*σ/(volume (closedBall (0:E) 1)).toReal)*∫⁻ q,ENNReal.ofReal (‖fderiv ℝ Y q‖^2) := by
  let φ: E → ℝ:=(projectorSmoothingBump E).normed volume
  let m:Measure E:=volume.withDensity (ENNReal.ofReal ∘ φ)
  let s:=ε*r
  have hs:0<s:=mul_pos hε hr
  let b:=projectorSmoothingBump E
  have hm:IsProbabilityMeasure m:=⟨by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    change (∫⁻ q,ENNReal.ofReal (φ q))=1
    rw [←ofReal_integral_eq_lintegral_ofReal b.integrable_normed
      (Eventually.of_forall b.nonneg_normed),b.integral_normed,ENNReal.ofReal_one]⟩
  letI:=hm
  have hSupp:Function.support φ⊆closedBall (0:E) 1:=by rw [b.support_normed_eq];exact ball_subset_closedBall
  have hmem:∀ᵐ z∂m,z∈closedBall (0:E) 1:=by
    rw [ae_iff]
    change volume.withDensity (ENNReal.ofReal ∘ φ) (closedBall (0:E) 1)ᶜ=0
    rw [withDensity_apply _ isClosed_closedBall.measurableSet.compl]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with z hz
    have hz':φ z=0:=Function.notMem_support.mp fun h=>hz (hSupp h)
    simp only [Function.comp_apply,hz',ENNReal.ofReal_zero,Pi.zero_apply]
  have hEq:projectorLocalConvolution φ s Y=projectorAverageTranslations m s Y:=funext fun x=>
    projectorLocalConvolution_eq_averageTranslations b.continuous_normed.measurable b.nonneg_normed b.normed_neg hSupp hs Y x
  have hY₂:MemLp Y 2 volume:=hY.continuous.memLp_of_hasCompactSupport hYC
  have hDY₂:MemLp (fderiv ℝ Y) 2 volume:=(hY.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (HasCompactSupport.fderiv (𝕜:=ℝ) hYC)
  obtain ⟨hZ,hZS⟩:=projectorVariable_localConvolution_smooth_support b.contDiff_normed hSupp hs hY.continuous hYC
  refine ⟨hZ,hZS,?_,?_,?_⟩
  · rw [hEq];exact projector_averageTranslations_l2_sq_le hmem s hY.continuous hY₂
  · rw [hEq];exact projector_averageTranslations_fderiv_l2_sq_le hmem s (hY.of_le (by simp)) hDY₂
  · rw [hEq]
    exact projector_discarded_smoothing_trace n hd hr hε hσ
      (fun t ht ht' z=>hGrowth t ht (ht'.trans (mul_le_of_le_one_left hr.le hε1)) z)
      hmem (hY.of_le (by simp)) hY₂ hDY₂

end YauGap.Rotation
