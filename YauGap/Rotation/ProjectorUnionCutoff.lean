module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic

@[expose] public section

open Filter Set Real
open scoped Topology ContDiff

namespace YauGap.Rotation

noncomputable section

private theorem smoothTransition_deriv_zero_outside {a : ℝ} (ha : a ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition a = 0 := by
  rcases not_and_or.mp ha with h | h
  · have ha : a < 0 := lt_of_not_ge h
    apply HasDerivAt.deriv
    apply (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ha] with b hb
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hb)
  · have ha : 1 < a := lt_of_not_ge h
    apply HasDerivAt.deriv
    apply (hasDerivAt_const a (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ha] with b hb
    exact Real.smoothTransition.one_of_one_le (le_of_lt hb)

private theorem smoothTransition_deriv_deriv_zero_outside {a : ℝ}
    (ha : a ∉ Icc (0 : ℝ) 1) : deriv (deriv Real.smoothTransition) a = 0 := by
  have hOpen : IsOpen (Icc (0 : ℝ) 1)ᶜ := isClosed_Icc.isOpen_compl
  apply HasDerivAt.deriv
  apply (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq
  filter_upwards [hOpen.mem_nhds ha] with b hb
  exact smoothTransition_deriv_zero_outside hb

/-- Uniform derivative bounds for the fixed truncation used for the union of bad balls. -/
theorem projector_truncation_deriv_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, |deriv Real.smoothTransition a| ≤ C ∧
      |deriv (deriv Real.smoothTransition) a| ≤ C := by
  have h₁ : ContDiff ℝ 1 (deriv Real.smoothTransition) :=
    (show ContDiff ℝ (1 + 1) Real.smoothTransition from Real.smoothTransition.contDiff).deriv'
  have h₂ := (h₁.continuous_deriv_one).abs
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.bddAbove_image
    (f := fun a ↦ |deriv Real.smoothTransition a|) h₁.continuous.abs.continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.bddAbove_image
    (f := fun a ↦ |deriv (deriv Real.smoothTransition) a|) h₂.continuousOn
  let C := max 1 (max B₁ B₂)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C, hC, fun a ↦ ?_⟩
  by_cases ha : a ∈ Icc (0 : ℝ) 1
  · exact ⟨(hB₁ (mem_image_of_mem _ ha)).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hB₂ (mem_image_of_mem _ ha)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  · simp [smoothTransition_deriv_zero_outside ha, smoothTransition_deriv_deriv_zero_outside ha, hC.le]

variable {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth truncation of the sum of the individual enlarged-ball cutoffs. -/
def projectorUnionCutoff (I : Finset ι) (p : ι → F → ℝ) (x : F) : ℝ :=
  Real.smoothTransition (∑ i ∈ I, p i x)

theorem projectorUnionCutoff_contDiff (I : Finset ι) (p : ι → F → ℝ)
    (hp : ∀ i ∈ I, ContDiff ℝ ∞ (p i)) : ContDiff ℝ ∞ (projectorUnionCutoff I p) :=
  Real.smoothTransition.contDiff.comp (ContDiff.sum hp)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem projectorUnionCutoff_range (I : Finset ι) (p : ι → F → ℝ) (x : F) :
    projectorUnionCutoff I p x ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem projectorUnionCutoff_eq_one (I : Finset ι) (p : ι → F → ℝ) {x : F}
    (h₀ : ∀ i ∈ I, 0 ≤ p i x) (h₁ : ∃ i ∈ I, p i x = 1) :
    projectorUnionCutoff I p x = 1 := by
  obtain ⟨i, hi, h⟩ := h₁
  apply Real.smoothTransition.one_of_one_le
  exact h.symm.trans_le (Finset.single_le_sum h₀ hi)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem projectorUnionCutoff_zero_outside (I : Finset ι) (p : ι → F → ℝ) (S : ι → Set F)
    (hp : ∀ i ∈ I, ∀ x ∉ S i, p i x = 0) {x : F} (hx : ∀ i ∈ I, x ∉ S i) :
    projectorUnionCutoff I p x = 0 := by
  have h : ∑ i ∈ I, p i x = 0 := Finset.sum_eq_zero (fun i hi ↦ hp i hi x (hx i hi))
  simp [projectorUnionCutoff, h]

/-- Both derivatives of the union cutoff come directly from differentiating
the fixed smooth truncation and the finite patch sum. -/
theorem projectorUnionCutoff_deriv_bounds (I : Finset ι) (p : ι → F → ℝ)
    (hp : ∀ i ∈ I, ContDiff ℝ 2 (p i)) (x : F)
    {C : ℝ} (hC : 0 ≤ C)
    (hTrunc : ∀ a : ℝ, |deriv Real.smoothTransition a| ≤ C ∧
      |deriv (deriv Real.smoothTransition) a| ≤ C) :
    ‖fderiv ℝ (projectorUnionCutoff I p) x‖ ≤ C * ∑ i ∈ I, ‖fderiv ℝ (p i) x‖ ∧
    ‖fderiv ℝ (fderiv ℝ (projectorUnionCutoff I p)) x‖ ≤
      C * (∑ i ∈ I, ‖fderiv ℝ (p i) x‖) ^ 2 +
        C * ∑ i ∈ I, ‖fderiv ℝ (fderiv ℝ (p i)) x‖ := by
  let P := fun y : F ↦ ∑ i ∈ I, p i y
  let d := deriv Real.smoothTransition
  let A := fderiv ℝ P
  have hP : ContDiff ℝ 2 P := ContDiff.sum hp
  have hD (y : F) : fderiv ℝ (projectorUnionCutoff I p) y = d (P y) • A y := by
    have h := (Real.smoothTransition.contDiff.differentiable_one (P y)).hasDerivAt.comp_hasFDerivAt y
      ((hP.differentiable (by norm_num) y).hasFDerivAt)
    exact h.fderiv
  have hA (y : F) : A y = ∑ i ∈ I, fderiv ℝ (p i) y := by
    exact fderiv_fun_sum (fun i hi ↦ (hp i hi).differentiable (by norm_num) y)
  have hL : ‖A x‖ ≤ ∑ i ∈ I, ‖fderiv ℝ (p i) x‖ := by
    rw [hA]
    exact norm_sum_le _ _
  have hd : Differentiable ℝ d := by
    have hh : ContDiff ℝ 1 d :=
      (show ContDiff ℝ (1 + 1) Real.smoothTransition from Real.smoothTransition.contDiff).deriv'
    exact hh.differentiable_one
  have hAc : ContDiff ℝ 1 A := hP.fderiv_right (m := 1) (by norm_num)
  have hD₂ :
      fderiv ℝ (fderiv ℝ (projectorUnionCutoff I p)) x =
        d (P x) • fderiv ℝ A x + ((deriv d (P x)) • A x).smulRight (A x) := by
    have hh := (hd _).hasDerivAt.comp_hasFDerivAt x ((hP.differentiable (by norm_num) x).hasFDerivAt)
    have hh' := (hh.smul ((hAc.differentiable_one x).hasFDerivAt)).fderiv
    rwa [show fderiv ℝ (projectorUnionCutoff I p) = (fun y ↦ d (P y) • A y) from funext hD]
  have hA₂ : ‖fderiv ℝ A x‖ ≤ ∑ i ∈ I, ‖fderiv ℝ (fderiv ℝ (p i)) x‖ := by
    have hdd (i : ι) (hi : i ∈ I) : DifferentiableAt ℝ (fderiv ℝ (p i)) x :=
      ((hp i hi).fderiv_right (m := 1) (by norm_num)).differentiable_one x
    have hAe : A = (fun y ↦ ∑ i ∈ I, fderiv ℝ (p i) y) := funext hA
    rw [hAe, fderiv_fun_sum hdd]
    exact norm_sum_le I (fun i ↦ fderiv ℝ (fderiv ℝ (p i)) x)
  constructor
  · rw [hD, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hTrunc (P x)).1 hL (norm_nonneg _) hC
  · rw [hD₂]
    refine (norm_add_le (d (P x) • fderiv ℝ A x)
      (((deriv d (P x)) • A x).smulRight (A x))).trans ?_
    have h₁ : ‖d (P x) • fderiv ℝ A x‖ ≤ C * ∑ i ∈ I, ‖fderiv ℝ (fderiv ℝ (p i)) x‖ := by
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs]
      exact mul_le_mul (hTrunc (P x)).1 hA₂ (norm_nonneg (fderiv ℝ A x)) hC
    have h₂ : ‖((deriv d (P x)) • A x).smulRight (A x)‖ ≤
        C * (∑ i ∈ I, ‖fderiv ℝ (p i) x‖) ^ 2 := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs, mul_assoc, ← sq]
      exact mul_le_mul (hTrunc (P x)).2 (pow_le_pow_left₀ (norm_nonneg _) hL 2) (sq_nonneg _) hC
    exact (add_le_add h₁ h₂).trans_eq (add_comm _ _)

end

end YauGap.Rotation
