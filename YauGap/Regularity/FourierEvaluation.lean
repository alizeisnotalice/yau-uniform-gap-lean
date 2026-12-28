module

public import YauGap.Regularity.Translation
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public noncomputable section

open scoped ComplexConjugate ContDiff FourierTransform MeasureTheory RealInnerProductSpace
  Topology
open Filter MeasureTheory Set

namespace YauGap.Regularity

variable {n : ℕ}

private def fourierKernel (S : Set (E n)) (ξ : E n) : E n → ℂ :=
  S.indicator (fun x => (Real.fourierChar ⟪x, ξ⟫ : ℂ))

private theorem norm_fourierKernel (S : Set (E n)) (ξ x : E n) :
    ‖fourierKernel S ξ x‖ = ‖S.indicator (fun _ => (1 : ℂ)) x‖ := by
  by_cases hx : x ∈ S <;> simp [fourierKernel, hx]

private theorem memLp_constantKernel {S : Set (E n)} (hS : IsCompact S) :
    MemLp (S.indicator (fun _ => (1 : ℂ))) 2 volume :=
  memLp_indicator_const 2 hS.isClosed.measurableSet.nullMeasurableSet 1 (.inr hS.measure_lt_top.ne)

private theorem memLp_fourierKernel {S : Set (E n)} (hS : IsCompact S) (ξ : E n) :
    MemLp (fourierKernel S ξ) 2 volume := by
  refine (memLp_constantKernel hS).of_le ?_ (ae_of_all _ fun x => (norm_fourierKernel S ξ x).le)
  have h : Continuous (fun x : E n => (Real.fourierChar ⟪x, ξ⟫ : ℂ)) :=
    continuous_subtypeVal.comp (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
  exact (h.measurable.indicator hS.isClosed.measurableSet).aestronglyMeasurable

abbrev complexifyL2 : Lp ℝ 2 (volume : Measure (E n)) →L[ℝ]
    Lp ℂ 2 (volume : Measure (E n)) :=
  Complex.ofRealCLM.compLpL 2 volume

/-- Fourier evaluation on functions supported on `S`, extended continuously to all of `L²`. -/
private def fourierEvaluation {S : Set (E n)} (hS : IsCompact S) (ξ : E n) :
    Lp ℝ 2 (volume : Measure (E n)) →L[ℝ] ℂ :=
  ((innerSL ℂ ((memLp_fourierKernel hS ξ).toLp (fourierKernel S ξ))).restrictScalars ℝ).comp
    complexifyL2

private theorem exists_uniform_fourierEvaluation_bound {S : Set (E n)} (hS : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : E n, ‖fourierEvaluation hS ξ‖ ≤ C := by
  let w := (memLp_constantKernel hS).toLp (S.indicator (fun _ => (1 : ℂ)))
  refine ⟨‖w‖ * ‖(complexifyL2 : Lp ℝ 2 (volume : Measure (E n)) →L[ℝ] _)‖,
    mul_nonneg (norm_nonneg _) (norm_nonneg _), fun ξ => ?_⟩
  unfold fourierEvaluation
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_restrictScalars, innerSL_apply_norm]
  refine mul_le_mul_of_nonneg_right (Lp.norm_eq_norm_of_ae_eq ?_).le (norm_nonneg _)
  filter_upwards [(memLp_fourierKernel hS ξ).coeFn_toLp, (memLp_constantKernel hS).coeFn_toLp]
    with x hx hx'
  rw [hx, hx', norm_fourierKernel]

private theorem fourierEvaluation_apply_of_ae_supported {S : Set (E n)} (hS : IsCompact S)
    (ξ : E n) (u : Lp ℝ 2 (volume : Measure (E n)))
    (hu : ∀ᵐ x ∂volume, x ∉ S → u x = 0) :
    fourierEvaluation hS ξ u = 𝓕 (fun x => (u x : ℂ)) ξ := by
  change inner ℂ ((memLp_fourierKernel hS ξ).toLp (fourierKernel S ξ)) (complexifyL2 u) = _
  rw [L2.inner_def, Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards [(memLp_fourierKernel hS ξ).coeFn_toLp,
    Complex.ofRealCLM.coeFn_compLpL u, hu] with x hx hx' hzero
  rw [hx, hx', Complex.ofRealCLM_apply, RCLike.inner_apply']
  by_cases h : x ∈ S
  · rw [fourierKernel, indicator_of_mem h, ← Circle.coe_inv_eq_conj, ← Real.fourierChar.map_neg_eq_inv]
    rfl
  · simp [hzero h]

private theorem fourier_l2Translation (u : Lp ℝ 2 (volume : Measure (E n))) (h ξ : E n) :
    𝓕 (fun x => (l2Translation h u x : ℂ)) ξ =
      Real.fourierChar ⟪ξ, h⟫ • 𝓕 (fun x => (u x : ℂ)) ξ := by
  have htranslate : (fun x => (l2Translation h u x : ℂ)) =ᵐ[volume] fun x => (u (x + h) : ℂ) :=
    (l2Translation_ae h u).fun_comp (fun a : ℝ => (a : ℂ))
  calc
    _ = 𝓕 (fun x => (u (x + h) : ℂ)) ξ := Real.fourier_congr_ae htranslate ξ
    _ = _ := by
      rw [real_inner_comm h ξ]
      exact congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
        (innerₗ (E n)) (fun x => (u x : ℂ)) h) ξ

private theorem norm_iteratedFDeriv_fourierPhase (ξ : E n) (a : ℂ) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun h : E n => Real.fourierChar ⟪ξ, h⟫ • a) 0 (fun _ => ξ)‖ =
      (2 * Real.pi) ^ m * (‖ξ‖ ^ 2) ^ m * ‖a‖ := by
  let L : E n →L[ℝ] E n →L[ℝ] ℝ := -innerSL ℝ
  let g : E n → ℂ := fun _ => a
  have heq : (fun h : E n => Real.fourierChar ⟪ξ, h⟫ • a) =
      VectorFourier.fourierIntegral Real.fourierChar (Measure.dirac ξ) L.toLinearMap₁₂ g := by
    ext h : 1
    simp [VectorFourier.fourierIntegral, L, g]
    rfl
  have hL : L ξ ξ = -‖ξ‖ ^ 2 := by
    change -⟪ξ, ξ⟫ = -‖ξ‖ ^ 2
    rw [real_inner_self_eq_norm_sq]
  have hm : (m : ℕ∞) ≤ ⊤ := le_top
  have hI (j : ℕ) (_ : (j : ℕ∞) ≤ ⊤) :
      Integrable (fun v => ‖v‖ ^ j * ‖g v‖) (Measure.dirac ξ) :=
    integrable_dirac (by finiteness)
  rw [heq, VectorFourier.iteratedFDeriv_fourierIntegral L hI aestronglyMeasurable_dirac hm]
  simp only [VectorFourier.fourierIntegral, integral_dirac, map_zero, neg_zero, AddChar.map_zero_eq_one,
    one_smul, VectorFourier.fourierPowSMulRight_apply, hL, Finset.prod_const, Finset.card_fin,
    norm_smul, norm_pow, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
    mul_one, Real.norm_eq_abs, abs_of_nonneg Real.pi_pos.le, abs_of_nonneg (norm_nonneg ξ), g,
    mul_assoc]

/-- A smooth `L²` translation orbit for a compactly supported function forces its Fourier
transform to have a bounded moment of every order. -/
theorem exists_fourier_pow_norm_bound_of_contDiffAt_l2Translation
    {u : Lp ℝ 2 (volume : Measure (E n))} {K : Set (E n)} (hK : IsCompact K)
    (hzero : ∀ᵐ x ∂volume, x ∉ K → u x = 0)
    (hs : ContDiffAt ℝ ∞ (fun h => l2Translation h u) 0) (m : ℕ) :
    ∃ C : ℝ, ∀ ξ : E n, ‖ξ‖ ^ m * ‖𝓕 (fun x => (u x : ℂ)) ξ‖ ≤ C := by
  obtain ⟨S, hS, -, hsupport⟩ := exists_isCompact_eventually_l2Translation_eq_zero_off hK hzero
  obtain ⟨B, hB, hbound⟩ := exists_uniform_fourierEvaluation_bound hS
  let A := iteratedFDeriv ℝ m (fun h => l2Translation h u) 0
  let c : ℝ := (2 * Real.pi) ^ m
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨B * ‖A‖ / c, fun ξ => ?_⟩
  let F := fourierEvaluation hS ξ
  let a := 𝓕 (fun x => (u x : ℂ)) ξ
  have heq : (F ∘ fun h => l2Translation h u) =ᶠ[𝓝 (0 : E n)]
      fun h => Real.fourierChar ⟪ξ, h⟫ • a := by
    filter_upwards [hsupport] with h hh
    exact (fourierEvaluation_apply_of_ae_supported hS ξ _ hh).trans (fourier_l2Translation u h ξ)
  have hnorm := (F.norm_iteratedFDeriv_comp_left hs (by simp : (m : ℕ∞ω) ≤ ∞)).trans
    (mul_le_mul_of_nonneg_right (hbound ξ) (norm_nonneg A))
  have h := (iteratedFDeriv ℝ m (F ∘ fun h => l2Translation h u) 0).le_opNorm (fun _ => ξ)
  rw [(heq.iteratedFDeriv ℝ m).eq_of_nhds] at hnorm
  rw [(heq.iteratedFDeriv ℝ m).eq_of_nhds, norm_iteratedFDeriv_fourierPhase] at h
  simp only [Finset.prod_const, Finset.card_fin] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right hnorm (pow_nonneg (norm_nonneg ξ) m))
  by_cases hz : ‖ξ‖ ^ m = 0
  · simp only [hz, zero_mul]
    exact div_nonneg (mul_nonneg hB (norm_nonneg _)) hc.le
  · have hz' : 0 < ‖ξ‖ ^ m := lt_of_le_of_ne (pow_nonneg (norm_nonneg _) _) (Ne.symm hz)
    apply (le_div_iff₀ hc).2
    apply (mul_le_mul_iff_left₀ hz').1
    calc
      ‖ξ‖ ^ m * ‖a‖ * c * ‖ξ‖ ^ m = c * (‖ξ‖ ^ 2) ^ m * ‖a‖ := by
        rw [pow_right_comm, pow_two (‖ξ‖ ^ m)]
        ring
      _ ≤ B * ‖A‖ * ‖ξ‖ ^ m := h'

end YauGap.Regularity
