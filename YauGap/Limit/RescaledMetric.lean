module

public import YauGap.Area.Linearization
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Instances.Matrix

/-! # Smooth metric coefficients under a shrinking coordinate dilation -/

@[expose] public noncomputable section

namespace YauGap.Limit

open Filter Set
open scoped Topology ContDiff InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
/-- Evaluation of a coefficient continuous at the chart center is uniformly
close to its central value on any bounded rescaled patch. -/
theorem tendstoUniformlyOn_dilate_of_continuousAt {K : Set E} (hK : Bornology.IsBounded K)
    {g : E → F} (hg : ContinuousAt g 0) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    TendstoUniformlyOn (fun i x => g (r i • x)) (fun _ => g 0) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨B, hB₀, hB⟩ := hK.exists_pos_norm_le
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hg ε hε
  have hsmall := (Metric.tendsto_nhds.mp hr (δ / B) (div_pos hδ hB₀))
  filter_upwards [hsmall] with i hi x hx
  rw [dist_comm]
  apply hclose
  rw [dist_zero_right, norm_smul]
  rw [dist_zero_right, lt_div_iff₀ hB₀] at hi
  exact (mul_le_mul_of_nonneg_left (hB x hx) (norm_nonneg _)).trans_lt hi

/-- Positive-order derivatives of smooth coefficients pick up a power of
the shrinking radius. This is uniform on a bounded rescaled patch. -/
theorem tendstoUniformlyOn_iteratedFDeriv_dilate {K : Set E}
    (hK : Bornology.IsBounded K) {g : E → F} (hg : ContDiff ℝ ∞ g)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) {k : ℕ} (hk : 0 < k) :
    TendstoUniformlyOn (fun i x => iteratedFDeriv ℝ k (fun z => g (r i • z)) x)
      (fun _ => 0) atTop K := by
  have hcont : Continuous (iteratedFDeriv ℝ k g) :=
    hg.continuous_iteratedFDeriv (by simp)
  have hu := tendstoUniformlyOn_dilate_of_continuousAt hK hcont.continuousAt hr
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  let B := ‖iteratedFDeriv ℝ k g 0‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  intro ε hε
  have hsmall : ∀ᶠ i in atTop, ‖r i ^ k‖ < ε / B := by
    have hpow := hr.pow k
    rw [zero_pow hk.ne'] at hpow
    simpa only [dist_zero_right] using Metric.tendsto_nhds.mp hpow (ε / B) (div_pos hε hB)
  filter_upwards [hsmall, hu 1 zero_lt_one] with i hi hi' x hx
  rw [iteratedFDeriv_comp_const_smul (r i) (hg.of_le (by simp)), dist_zero_left, norm_smul]
  have hbnd : ‖iteratedFDeriv ℝ k g (r i • x)‖ ≤ B := by
    have h := norm_le_norm_add_norm_sub (iteratedFDeriv ℝ k g 0) (iteratedFDeriv ℝ k g (r i • x))
    rw [← dist_eq_norm] at h
    exact h.trans (add_le_add le_rfl (hi' x hx).le)
  exact (mul_le_mul_of_nonneg_left hbnd (norm_nonneg _)).trans_lt
    ((lt_div_iff₀ hB).mp hi)

/-- For a smooth immersed chart, the metric of the parametrization
(x \mapsto X(rx)), divided by (r^2), is the original Gram matrix at
(rx). This calculation also fixes the convention for the volume density. -/
theorem chartGram_dilate {n m : ℕ} {X : YauGap.E n → YauGap.E m}
    (r : ℝ) (x : YauGap.E n) :
    YauGap.Area.chartGram (fun z => X (r • z)) x = r ^ 2 • YauGap.Area.chartGram X (r • x) := by
  have hc : fderiv ℝ (fun z => X (r • z)) x = r • fderiv ℝ X (r • x) := by
    exact fderiv_comp_smul r
  ext i j
  simp only [YauGap.Area.chartGram, hc, Matrix.gram_apply, Matrix.smul_apply,
    smul_apply, real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
  ring

/-- If the central chart frame is orthonormal, the rescaled metric entries
converge uniformly to the Euclidean metric. -/
theorem rescaled_chartGram_tendsto {n m : ℕ} {X : YauGap.E n → YauGap.E m}
    (hX : ContDiffAt ℝ 1 X 0) (h0 : YauGap.Area.chartGram X 0 = 1)
    {K : Set (YauGap.E n)} (hK : Bornology.IsBounded K) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (i j : Fin n) :
    TendstoUniformlyOn (fun a x => YauGap.Area.chartGram X (r a • x) i j)
      (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) i j) atTop K := by
  have hD : ContinuousAt (fderiv ℝ X) 0 := hX.continuousAt_fderiv (by norm_num)
  have hcontin : ContinuousAt (fun x => YauGap.Area.chartGram X x i j) 0 := by
    exact (hD.clm_apply (continuousAt_const (y := EuclideanSpace.basisFun (Fin n) ℝ i))).inner
      (hD.clm_apply (continuousAt_const (y := EuclideanSpace.basisFun (Fin n) ℝ j)))
  simpa only [h0] using tendstoUniformlyOn_dilate_of_continuousAt hK hcontin hr


/-- The induced volume element of a dilated chart scales by the dimension
power of the radius. The same formula applies to a surface chart. -/
theorem chartJacobian_dilate {n m : ℕ} (X : YauGap.E n → YauGap.E m)
    (r : ℝ) (hr : 0 ≤ r) (x : YauGap.E n) :
    YauGap.Area.jacobian (fun z => X (r • z)) x =
      r ^ n * YauGap.Area.jacobian X (r • x) := by
  rw [YauGap.Area.jacobian_eq_normDet, YauGap.Area.jacobian_eq_normDet, fderiv_comp_smul]
  change (r • (fderiv ℝ X (r • x)).toLinearMap).normDet = _
  rw [LinearMap.normDet_smul, finrank_euclideanSpace_fin, Real.norm_of_nonneg hr]

/-- The volume element in rescaled orthonormal-at-center coordinates tends
uniformly to Lebesgue density. -/
theorem rescaled_chartJacobian_tendsto {n m : ℕ} {X : YauGap.E n → YauGap.E m}
    (hX : ContDiffAt ℝ 1 X 0) (h0 : YauGap.Area.chartGram X 0 = 1)
    {K : Set (YauGap.E n)} (hK : Bornology.IsBounded K) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) :
    TendstoUniformlyOn (fun a x => YauGap.Area.jacobian X (r a • x))
      (fun _ => 1) atTop K := by
  have hD : ContinuousAt (fderiv ℝ X) 0 := hX.continuousAt_fderiv (by norm_num)
  have hG : ContinuousAt (YauGap.Area.chartGram X) 0 := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact (hD.clm_apply (continuousAt_const (y := EuclideanSpace.basisFun (Fin n) ℝ i))).inner
      (hD.clm_apply (continuousAt_const (y := EuclideanSpace.basisFun (Fin n) ℝ j)))
  have hJ : ContinuousAt (YauGap.Area.jacobian X) 0 :=
    Real.continuous_sqrt.continuousAt.comp (continuous_id.matrix_det.continuousAt.comp hG)
  have hJ₀ : YauGap.Area.jacobian X 0 = 1 := by simp [YauGap.Area.jacobian, h0]
  simpa only [hJ₀] using tendstoUniformlyOn_dilate_of_continuousAt hK hJ hr

/-- A lower order coefficient of a scaled connection carries a factor
of the radius. Only boundedness near the chart center is needed. -/
theorem tendstoUniformlyOn_scaled_dilate_of_continuousAt
    {K : Set E} (hK : Bornology.IsBounded K) {g : E → F} (hg : ContinuousAt g 0)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    TendstoUniformlyOn (fun i x => r i • g (r i • x)) (fun _ => 0) atTop K := by
  have hu := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_dilate_of_continuousAt hK hg hr)
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  let B := ‖g 0‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hsmall := Metric.tendsto_nhds.mp hr (ε / B) (div_pos hε hB)
  filter_upwards [hsmall, hu 1 zero_lt_one] with i hi hi' x hx
  rw [dist_zero_right] at hi
  rw [dist_zero_left, norm_smul]
  have hn : ‖g (r i • x)‖ ≤ B := by
    have h := norm_le_norm_add_norm_sub (g 0) (g (r i • x))
    rw [← dist_eq_norm] at h
    exact h.trans (add_le_add le_rfl (hi' x hx).le)
  exact (mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans_lt
    ((lt_div_iff₀ hB).mp hi)

end YauGap.Limit
