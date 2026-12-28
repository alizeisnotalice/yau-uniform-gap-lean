module

public import YauGap.Sampling.ActualSpatialCutoffDerivatives
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Original (6.4) differentiated spatial cutoff error: actual finite-list Cauchy--Schwarz -/

@[expose] public noncomputable section
open Filter Function MeasureTheory Finset Set
open scoped ENNReal InnerProductSpace BigOperators
namespace YauGap.Sampling

variable {X ι κ V:Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem actualSpatial_profile_pair_abs (J:Finset κ) (φ:κ→ℝ) (g:V) (u:κ→V)
    (hφ:∑m∈J,φ m^2≤1) :
    |∑m∈J,φ m*⟪g,u m⟫_ℝ|≤‖g‖*Real.sqrt (∑m∈J,‖u m‖^2) := by
  calc
    _≤∑m∈J,|φ m*⟪g,u m⟫_ℝ|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑m∈J,|φ m| * (‖g‖*‖u m‖):=sum_le_sum (fun m _=>by
      rw [abs_mul];exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _))
    _=‖g‖*∑m∈J,|φ m| * ‖u m‖:=by rw [mul_sum];apply sum_congr rfl;intro m _;ring
    _≤‖g‖*(Real.sqrt (∑m∈J,(|φ m|)^2)*Real.sqrt (∑m∈J,‖u m‖^2)):=
      mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt J _ _) (norm_nonneg _)
    _≤_:=by
      simp only [sq_abs]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hφ)

theorem actualSpatial_profile_pair_integrable (μ:Measure X) {φ:X→ℝ} (hm:Measurable φ)
    (hφ:∀x,|φ x|≤1) {g u:X→V} (hg:MemLp g 2 μ) (hu:MemLp u 2 μ) :
    Integrable (fun x=>φ x*⟪g x,u x⟫_ℝ) μ := by
  have hI:Integrable (fun x=>‖g x‖*‖u x‖) μ:=hg.norm.integrable_mul hu.norm
  refine Integrable.mono' hI (hm.aestronglyMeasurable.mul
    (hg.aestronglyMeasurable.inner hu.aestronglyMeasurable)) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hφ x)).trans (abs_real_inner_le_norm _ _)

theorem actualSpatial_profile_trace_error_one (μ:Measure X) (J:Finset κ)
    (φ:κ→X→ℝ) (g:X→V) (u:κ→X→V)
    (hφm:∀m∈J,Measurable (φ m)) (hφ:∀x,∑m∈J,(φ m x)^2≤1)
    (hg:MemLp g 2 μ) (hu:∀m∈J,MemLp (u m) 2 μ) :
    |∑m∈J,∫ x,φ m x*⟪g x,u m x⟫_ℝ∂μ|≤
      Real.sqrt (∫ x,‖g x‖^2∂μ)*Real.sqrt (∑m∈J,∫ x,‖u m x‖^2∂μ) := by
  let A:=fun x=>‖g x‖
  let B:=fun x=>Real.sqrt (∑m∈J,‖u m x‖^2)
  have hA:MemLp A 2 μ:=hg.norm
  have hB0:∀ x,0≤B x:=fun _=>Real.sqrt_nonneg _
  have hBsq (x:X):B x^2=∑m∈J,‖u m x‖^2:=Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))
  have hBm:AEStronglyMeasurable B μ:=by
    have hM : AEMeasurable (fun x=>∑m∈J,‖u m x‖^2) μ:=
      by
        have he : (fun x=>∑m∈J,‖u m x‖^2) = ∑m∈J,(fun x=>‖u m x‖^2):=by funext x;simp only [Finset.sum_apply]
        rw [he]
        exact Finset.aemeasurable_sum J (fun m hm=>((hu m hm).aestronglyMeasurable.norm.aemeasurable.pow_const (2:ℕ)))
    exact (Real.continuous_sqrt.measurable.comp_aemeasurable hM).aestronglyMeasurable
  have hBI:Integrable (fun x=>B x^2) μ:=by
    simp_rw [hBsq]
    exact integrable_finsetSum J (fun m hm=>(hu m hm).norm.integrable_sq)
  have hB:MemLp B 2 μ:=(memLp_two_iff_integrable_sq hBm).2 hBI
  have hAB:Integrable (fun x=>A x*B x) μ:=hA.integrable_mul hB
  have hTerm (m:κ) (hm:m∈J):Integrable (fun x=>φ m x*⟪g x,u m x⟫_ℝ) μ:=by
    apply actualSpatial_profile_pair_integrable μ (hφm m hm) _ hg (hu m hm)
    intro x
    have h:= (Finset.single_le_sum (f:=fun k=>(φ k x)^2) (fun _ _=>sq_nonneg _) hm).trans (hφ x)
    nlinarith [sq_abs (φ m x),abs_nonneg (φ m x)]
  let Q:=fun x=>∑m∈J,φ m x*⟪g x,u m x⟫_ℝ
  have hQI:Integrable Q μ:=integrable_finsetSum J hTerm
  have hPoint : ∀x,|Q x|≤A x*B x:=fun x=>actualSpatial_profile_pair_abs J (fun m=>φ m x) (g x) (fun m=>u m x) (hφ x)
  have hEq: (∑m∈J,∫ x,φ m x*⟪g x,u m x⟫_ℝ∂μ)=∫x,Q x∂μ:= (integral_finsetSum J hTerm).symm
  rw [hEq]
  have hHolder:(2:ℝ).HolderConjugate 2:=by apply Real.holderConjugate_iff.mpr;norm_num
  have hCS:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) hHolder
    (Eventually.of_forall (fun x=>norm_nonneg (g x))) (Eventually.of_forall hB0)
    (by simpa using hA) (by simpa using hB)
  have hCS' : (∫x,A x*B x∂μ)≤Real.sqrt (∫x,‖g x‖^2∂μ)*Real.sqrt (∑m∈J,∫x,‖u m x‖^2∂μ):=by
    rw [←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at hCS
    simp only [Real.rpow_two,hBsq, A] at hCS
    rw [integral_finsetSum J (fun m hm=>(hu m hm).norm.integrable_sq)] at hCS
    exact hCS
  exact (abs_integral_le_integral_abs (f:=Q)).trans
    ((integral_mono hQI.abs hAB hPoint).trans hCS')

/-- Actual original (6.4) error with no dependence on the number of
profiles and no extra L∞ bound on their derivatives. -/
theorem actualSpatial_profile_trace_error (μ:Measure X) (I:Finset ι) (J:Finset κ)
    (φ:κ→X→ℝ) (g:ι→X→V) (u:ι→κ→X→V)
    (hφm:∀m∈J,Measurable (φ m)) (hφ:∀x,∑m∈J,(φ m x)^2≤1)
    (hg:∀r∈I,MemLp (g r) 2 μ) (hu:∀r∈I,∀m∈J,MemLp (u r m) 2 μ) :
    |∑r∈I,∑m∈J,∫x,φ m x*⟪g r x,u r m x⟫_ℝ∂μ|≤
      Real.sqrt (∑r∈I,∫x,‖g r x‖^2∂μ)*
      Real.sqrt (∑r∈I,∑m∈J,∫x,‖u r m x‖^2∂μ) := by
  let A:=fun r=>∫x,‖g r x‖^2∂μ
  let B:=fun r=>∑m∈J,∫x,‖u r m x‖^2∂μ
  have hA (r:ι):0≤A r:=integral_nonneg (fun _=>sq_nonneg _)
  have hB (r:ι):0≤B r:=sum_nonneg (fun _ _=>integral_nonneg (fun _=>sq_nonneg _))
  calc
    _≤∑r∈I,|∑m∈J,∫x,φ m x*⟪g r x,u r m x⟫_ℝ∂μ|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑r∈I,Real.sqrt (A r)*Real.sqrt (B r):=sum_le_sum (fun r hr=>actualSpatial_profile_trace_error_one μ J φ (g r) (u r) hφm hφ (hg r hr) (hu r hr))
    _≤Real.sqrt (∑r∈I,Real.sqrt (A r)^2)*Real.sqrt (∑r∈I,Real.sqrt (B r)^2):=
      Real.sum_mul_le_sqrt_mul_sqrt I _ _
    _=_:=by simp only [Real.sq_sqrt (hA _),Real.sq_sqrt (hB _)];rfl

end YauGap.Sampling
