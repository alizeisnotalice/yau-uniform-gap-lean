module

public import YauGap.Sampling.ActualSpatialCutoffClamp

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Rotation YauGap.Harmonic
variable {n:ℕ} {M:Set (E (n+2))}

/-- A true trace cutoff times a bounded globally Lipschitz upper-distance
gate. Its energy depends on the measure of the value gate support rather
than the total area of the moving surface. -/
theorem actualSpatial_contactGate_budget (hM:Hypersurface M) {a:ℝ≥0∞} (ha:a≠⊤)
    (G U:E (n+2)→ℝ) (hG:ContDiff ℝ ∞ G)
    (hRange:∀x,0≤G x∧G x≤1) (hURange:∀x,0≤U x∧U x≤1)
    {L:ℝ≥0} (hU:LipschitzWith L U) :
    let μ:=a•surfaceMeasure M
    let η:=fun x=>G x*U x
    let m:=μ.real (M∩support G)
    LocallyLipschitzOn M η ∧ Integrable (fun x=>η x^2) μ ∧
    Integrable (fun x=>‖intrinsicTraceGradient M η x‖^2) μ ∧
    (∫x,η x^2∂μ)≤m ∧
    (∫x,‖intrinsicTraceGradient M η x‖^2∂μ)≤
      2*(∫x,‖intrinsicTraceGradient M G x‖^2∂μ)+2*(L:ℝ)^2*m := by
  let μ:=a•surfaceMeasure M
  let η:=fun x=>G x*U x
  let S:=M∩support G
  let m:=μ.real S
  let : IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let : IsFiniteMeasure μ:=Measure.smul_finite _ ha
  have hS:MeasurableSet S:=hM.1.measurableSet.inter (isOpen_ne_fun hG.continuous continuous_const).measurableSet
  have hOn : ∀ᵐ x∂μ,x∈M:=Measure.ae_smul_measure (ae_restrict_mem (μ:=μHE[n]) hM.1.measurableSet) _
  have hGm:Measurable (fun x=>‖intrinsicTraceGradient M G x‖^2):=(intrinsicTraceGradient_measurable hM _).norm.pow_const 2
  have hGint:Integrable (fun x=>‖intrinsicTraceGradient M G x‖^2) μ:=by
    apply ((integrable_surfaceGradient_sq hM (hG.of_le (by simp))).smul_measure ha).congr
    filter_upwards [hOn] with x hx
    rw [actualSpatial_intrinsic_smooth_eq hM hG hx]
  have hI:Integrable (S.indicator (fun _=>1: E (n+2)→ℝ)) μ:=(integrable_const _).indicator hS
  have hIreal:(∫x,S.indicator (fun _=>1: E (n+2)→ℝ) x∂μ)=m:=by
    rw [integral_indicator hS]
    simp [m,measureReal_def]
  have hηm:Measurable η:=hG.continuous.measurable.mul hU.continuous.measurable
  have hηrange (x:E (n+2)):0≤η x∧η x≤1:=
    ⟨mul_nonneg (hRange x).1 (hURange x).1,(mul_le_of_le_one_right (hRange x).1 (hURange x).2).trans (hRange x).2⟩
  have hηsq:∀ᵐ x∂μ,η x^2≤S.indicator (fun _=>1: E (n+2)→ℝ) x:=by
    filter_upwards [hOn] with x hx
    by_cases h:x∈S
    · rw [indicator_of_mem h]
      exact (pow_le_pow_left₀ (hηrange x).1 (hηrange x).2 2).trans_eq (one_pow _)
    · rw [indicator_of_notMem h]
      have hG0:G x=0:=notMem_support.mp (fun ht=>h ⟨hx,ht⟩)
      simp [η,hG0]
  have hηI:Integrable (fun x=>η x^2) μ:=hI.mono' (hηm.pow_const 2).aestronglyMeasurable
      (hηsq.mono fun x hx=>by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hx)
  have hchain : intrinsicTraceGradient M η =ᵐ[μ] fun x=>G x•intrinsicTraceGradient M U x+U x•intrinsicTraceGradient M G x :=
    Measure.ae_smul_measure (actualSpatial_intrinsic_mul_ae hM hG hU) _
  have hmajor:∀ᵐ x∂μ,‖intrinsicTraceGradient M η x‖^2≤
      2*‖intrinsicTraceGradient M G x‖^2+2*(L:ℝ)^2*S.indicator (fun _=>1: E (n+2)→ℝ) x:=by
    filter_upwards [hchain,hOn] with x hx hxM
    rw [hx]
    refine (actualSpatial_norm_sum_sq _ _).trans ?_
    simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    have h₁: G x^2≤S.indicator (fun _=>1: E (n+2)→ℝ) x:=by
      by_cases h:x∈S
      · rw [indicator_of_mem h];exact (pow_le_pow_left₀ (hRange x).1 (hRange x).2 2).trans_eq (one_pow _)
      · rw [indicator_of_notMem h]
        have hG0:G x=0:=notMem_support.mp (fun ht=>h ⟨hxM,ht⟩)
        simp [hG0]
    have h₂:U x^2≤1:=(pow_le_pow_left₀ (hURange x).1 (hURange x).2 2).trans_eq (one_pow _)
    have h₃:‖intrinsicTraceGradient M U x‖^2≤(L:ℝ)^2:=
      pow_le_pow_left₀ (norm_nonneg _) (intrinsicTraceGradient_lipschitz_bound hM hU x) _
    have hB:=mul_le_mul h₁ h₃ (sq_nonneg _) (indicator_nonneg (fun _ _=>by norm_num) _)
    have hC:=mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖intrinsicTraceGradient M G x‖)
    nlinarith [hB,hC]
  let E:=fun x=>2*‖intrinsicTraceGradient M G x‖^2+2*(L:ℝ)^2*S.indicator (fun _=>1:E (n+2)→ℝ) x
  have hE:Integrable E μ:=(hGint.const_mul _).add (hI.const_mul _)
  have hηG:Integrable (fun x=>‖intrinsicTraceGradient M η x‖^2) μ:=
    hE.mono' ((intrinsicTraceGradient_measurable hM η).norm.pow_const 2).aestronglyMeasurable
      (hmajor.mono fun x hx=>by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hx)
  have hGlocal : LocallyLipschitzOn M G := (hG.of_le (by simp : (1:ℕ∞ω)≤(∞:ℕ∞ω))).locallyLipschitz.locallyLipschitzOn
  obtain ⟨K,hK⟩:=hGlocal.exists_lipschitzOnWith_of_compact hM.1
  have hηlip:LipschitzOnWith (K+L) η M:=by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,NNReal.coe_add,add_mul]
    change |G x*U x-G y*U y|≤_
    have h₁:=hK.dist_le_mul x hx y hy
    have h₂:=hU.dist_le_mul x y
    rw [Real.dist_eq] at h₁ h₂
    calc
      _=|(G x-G y)*U x+G y*(U x-U y)|:=by congr 1;ring
      _≤|G x-G y| *|U x|+|G y| *|U x-U y|:=by simpa only [abs_mul] using abs_add_le ((G x-G y)*U x) (G y*(U x-U y))
      _≤|G x-G y|+|U x-U y|:=add_le_add
        (mul_le_of_le_one_right (abs_nonneg _) (by rw [abs_of_nonneg (hURange x).1];exact (hURange x).2))
        (mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_nonneg (hRange y).1];exact (hRange y).2))
      _≤_:=add_le_add h₁ h₂
  refine ⟨(fun x hx=>⟨_,M,self_mem_nhdsWithin,hηlip⟩),hηI,hηG,?_,?_⟩
  · change (∫x,η x^2∂μ)≤m
    rw [←hIreal]
    exact integral_mono_ae hηI hI hηsq
  · have H:=integral_mono_ae hηG hE hmajor
    change _≤∫x,E x∂μ at H
    dsimp [E] at H
    rw [integral_add (hGint.const_mul _) (hI.const_mul _),integral_const_mul,integral_const_mul,hIreal] at H
    exact H

end YauGap.Sampling
