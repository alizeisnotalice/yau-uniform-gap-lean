module

public import YauGap.Rotation.ScalarKernel
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal ContDiff

namespace YauGap.Rotation

noncomputable section

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- Convolution in a Euclidean chart at radius r for a kernel supported in the unit
ball. The amplitude is r to the negative power of the ambient dimension. -/
def projectorLocalConvolution (φ : E → ℝ) (r : ℝ) (Y : E → W) (x : E) : W :=
  ∫ z in closedBall x r,
    ((r ^ Module.finrank ℝ E)⁻¹ * φ (r⁻¹ • (x - z))) • Y z

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [Nontrivial E] [NormedSpace ℝ W] [CompleteSpace W] in
/-- The finite-volume version of the L² Cauchy–Schwarz bound for the L¹ norm. -/
theorem integral_norm_le_sqrt_measure_mul_sqrt_energy {m : Measure E} [IsFiniteMeasure m]
    {Y : E → W} (hY : MemLp Y 2 m) :
    (∫ z, ‖Y z‖ ∂m) ≤ √(m univ).toReal * √(∫ z, ‖Y z‖ ^ 2 ∂m) := by
  have h₂ : (2 : ℝ).HolderConjugate 2 := by
    apply Real.holderConjugate_iff.mpr
    norm_num
  have hN : MemLp (fun z ↦ ‖Y z‖) (ENNReal.ofReal 2) m := by
    simpa only [ENNReal.ofReal_ofNat] using hY.norm
  have hOne : MemLp (fun _ : E ↦ (1 : ℝ)) (ENNReal.ofReal 2) m := memLp_const 1
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := m) h₂
    (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hOne hN
  have hInt : (∫ _ : E, (1 : ℝ) ^ (2 : ℝ) ∂m) = (m univ).toReal := by
    simp [measureReal_def]
  rw [hInt, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hh
  simpa only [one_mul, Real.rpow_two] using hh

omit [CompleteSpace W] in
/-- Pointwise smoothing bound, with the L² energy restricted to the actual kernel
support and the correct ambient power of r. -/
theorem projectorLocalConvolution_sq_le {φ : E → ℝ} (hφ : Continuous φ)
    {K : ℝ} (hK : 0 ≤ K) (hφK : ∀ z, ‖φ z‖ ≤ K)
    {r : ℝ} (hr : 0 < r) {Y : E → W} (hY : MemLp Y 2 volume) (x : E) :
    r ^ Module.finrank ℝ E * ‖projectorLocalConvolution φ r Y x‖ ^ 2 ≤
      K ^ 2 * (volume (closedBall (0 : E) 1)).toReal * ∫ z in closedBall x r, ‖Y z‖ ^ 2 := by
  let d := Module.finrank ℝ E
  let m : Measure E := volume.restrict (closedBall x r)
  let v := (volume (closedBall (0 : E) 1)).toReal
  let I := ∫ z, ‖Y z‖ ^ 2 ∂m
  let ψ (z : E) := (r ^ d)⁻¹ * φ (r⁻¹ • (x - z))
  have hm : IsFiniteMeasure m :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall x r).measure_lt_top.ne
  have hYr : MemLp Y 2 m := hY.mono_measure Measure.restrict_le_self
  have hYn : Integrable (fun z ↦ ‖Y z‖) m :=
    (hYr.integrable (by norm_num)).norm
  have hd₀ : 0 < r ^ d := pow_pos hr _
  have hψ : Continuous ψ :=
    continuous_const.mul (hφ.comp (continuous_const.smul (continuous_const.sub continuous_id)))
  have hψb (z : E) : ‖ψ z‖ ≤ (r ^ d)⁻¹ * K := by
    dsimp only [ψ]
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hd₀.le)]
    exact mul_le_mul_of_nonneg_left (hφK _) (inv_nonneg.mpr hd₀.le)
  have hΥ : ∀ z, ‖ψ z • Y z‖ ≤ ((r ^ d)⁻¹ * K) * ‖Y z‖ := fun z ↦ by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hψb z) (norm_nonneg _)
  have hIntNorm : Integrable (fun z ↦ ‖ψ z • Y z‖) m := by
    refine ((hYn.const_mul _ : Integrable (fun z ↦ ((r ^ d)⁻¹ * K) * ‖Y z‖) m)).mono'
      (hψ.measurable.aestronglyMeasurable.smul hYr.aestronglyMeasurable).norm ?_
    exact Filter.Eventually.of_forall fun z ↦ by simpa only [norm_norm] using hΥ z
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hMass : (m univ).toReal = r ^ d * v := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact closedBall_realVolume x hr.le
  have hnorm : ‖projectorLocalConvolution φ r Y x‖ ≤ ((r ^ d)⁻¹ * K) * (√(r ^ d * v) * √I) := by
    calc
      _ ≤ ∫ z, ‖ψ z • Y z‖ ∂m := norm_integral_le_integral_norm _
      _ ≤ ∫ z, ((r ^ d)⁻¹ * K) * ‖Y z‖ ∂m :=
        integral_mono hIntNorm (hYn.const_mul _) hΥ
      _ = ((r ^ d)⁻¹ * K) * ∫ z, ‖Y z‖ ∂m := integral_const_mul _ _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (inv_nonneg.mpr hd₀.le) hK)
        simpa only [hMass] using integral_norm_le_sqrt_measure_mul_sqrt_energy hYr
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  calc
    _ ≤ r ^ d * (((r ^ d)⁻¹ * K) * (√(r ^ d * v) * √I)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hd₀.le
    _ = K ^ 2 * v * I := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hd₀.le hv), Real.sq_sqrt hI]
      field_simp

omit [CompleteSpace W] in
/-- At one radius, cover by balls with bounded overlap after enlarging by the
smoothing radius. This constructs the squared supremum bounds used for projector
replacement and controls their sum by the volumetric L² energy. -/
theorem projector_smoothing_patch_budget {ι : Type*} (patches : Finset ι) (b : ι → E)
    {φ : E → ℝ} (hφ : Continuous φ) {K : ℝ} (hK : 0 ≤ K) (hφK : ∀ z, ‖φ z‖ ≤ K)
    {r ε R N : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hOverlap : ∀ z, ∑ i ∈ patches, (closedBall (b i) (R + ε * r)).indicator
      (fun _ : E ↦ (1 : ℝ)) z ≤ N)
    {Y : E → W} (hY : MemLp Y 2 volume) :
    ∃ supSq : ι → ℝ, (∀ i ∈ patches, 0 ≤ supSq i) ∧
      (∀ i ∈ patches, ∀ x ∈ closedBall (b i) R,
        ‖projectorLocalConvolution φ (ε * r) Y x‖ ^ 2 ≤ supSq i) ∧
      r ^ Module.finrank ℝ E * ∑ i ∈ patches, supSq i ≤
        (K ^ 2 * (volume (closedBall (0 : E) 1)).toReal / ε ^ Module.finrank ℝ E) * N *
          ∫ z, ‖Y z‖ ^ 2 := by
  classical
  let d := Module.finrank ℝ E
  let C := K ^ 2 * (volume (closedBall (0 : E) 1)).toReal
  let V (i : ι) := closedBall (b i) (R + ε * r)
  let f (z : E) := ‖Y z‖ ^ 2
  let supSq (i : ι) := C / (ε * r) ^ d * ∫ z in V i, f z
  have hεr : 0 < ε * r := mul_pos hε hr
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hfInt : Integrable f volume := hY.integrable_norm_pow (by decide)
  have hf₀ (z : E) : 0 ≤ f z := sq_nonneg _
  refine ⟨supSq, fun i _ ↦ mul_nonneg (div_nonneg hC (pow_nonneg hεr.le _))
    (integral_nonneg hf₀), ?_, ?_⟩
  · intro i _ x hx
    have hsub : closedBall x (ε * r) ⊆ V i := fun z hz ↦
      mem_closedBall.mpr ((dist_triangle z x (b i)).trans
        (by linarith only [mem_closedBall.mp hz, mem_closedBall.mp hx]))
    have hb := (projectorLocalConvolution_sq_le hφ hK hφK hεr hY x).trans
      (mul_le_mul_of_nonneg_left (setIntegral_mono_set hfInt.integrableOn
        (Filter.Eventually.of_forall hf₀) (Filter.Eventually.of_forall hsub)) hC)
    have h' : ‖projectorLocalConvolution φ (ε * r) Y x‖ ^ 2 ≤
        (C * ∫ z in V i, f z) / (ε * r) ^ d :=
      (le_div_iff₀ (pow_pos hεr d)).mpr (by rw [mul_comm]; exact hb)
    exact h'.trans_eq (by dsimp only [supSq]; ring)
  · have hsum : ∑ i ∈ patches, ∫ z in V i, f z ≤ N * ∫ z, f z := by
      calc
        _ = ∫ z, ∑ i ∈ patches, (V i).indicator f z := by
          rw [integral_finsetSum _ (fun i _ ↦ hfInt.indicator isClosed_closedBall.measurableSet)]
          simp only [V, integral_indicator isClosed_closedBall.measurableSet]
        _ ≤ ∫ z, N * f z := by
          apply integral_mono (integrable_finsetSum _ (fun i _ ↦
            hfInt.indicator isClosed_closedBall.measurableSet)) (hfInt.const_mul _)
          intro z
          have he (i : ι) : (V i).indicator f z =
              (V i).indicator (fun _ ↦ (1 : ℝ)) z * f z := by
            simpa only [one_mul] using Set.indicator_mul_left (i := z) (V i) (fun _ ↦ (1 : ℝ)) f
          change (∑ i ∈ patches, (V i).indicator f z) ≤ N * f z
          simp_rw [he]
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (hOverlap z) (hf₀ z)
        _ = _ := integral_const_mul _ _
    calc
      _ = (C / ε ^ d) * ∑ i ∈ patches, ∫ z in V i, f z := by
        change r ^ d * (∑ i ∈ patches, C / (ε * r) ^ d * ∫ z in V i, f z) = _
        rw [← Finset.mul_sum, ← mul_assoc, mul_pow]
        field_simp
      _ ≤ (C / ε ^ d) * (N * ∫ z, f z) :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg hC (pow_nonneg hε.le _))
      _ = _ := (mul_assoc _ _ _).symm


/-- A fixed unit-ball bump used for Euclidean chart smoothing in the patch budget. -/
def projectorSmoothingBump (E : Type*) [NormedAddCommGroup E] :
    ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The test supremum budget applies to a smooth, nonnegative, probability-normalized
kernel supported on the unit ball. -/
theorem exists_projector_smoothing_kernel (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ (φ : E → ℝ) (K : ℝ), ContDiff ℝ ∞ φ ∧ Function.support φ = ball (0 : E) 1 ∧
      (∫ z, φ z) = 1 ∧ 0 < K ∧ (∀ z, 0 ≤ φ z ∧ ‖φ z‖ ≤ K) := by
  let b := projectorSmoothingBump E
  let M := ∫ z, b z
  have hM : 0 < M := b.integral_pos
  refine ⟨b.normed volume, M⁻¹, b.contDiff_normed, b.support_normed_eq, b.integral_normed,
    inv_pos.mpr hM, fun x ↦ ⟨b.nonneg_normed x, ?_⟩⟩
  rw [Real.norm_of_nonneg (b.nonneg_normed x), b.normed_def, div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right b.le_one (inv_nonneg.mpr hM.le)).trans_eq (one_mul _)

end

end YauGap.Rotation
