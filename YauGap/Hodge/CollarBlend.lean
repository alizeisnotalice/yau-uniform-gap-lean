module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

open scoped ContDiff Topology
open Filter Function Metric Set

namespace YauGap.Hodge

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exterior derivative of a one-form in vector-space coordinates. -/
def flatExterior (α : E → E →L[ℝ] ℝ) (q u v : E) : ℝ :=
  fderiv ℝ α q u v - fderiv ℝ α q v u

/-- The smooth step changing from zero to one across the interval [-1,1]. -/
def collarStep (t : ℝ) : ℝ := Real.smoothTransition ((t + 1) / 2)

theorem contDiff_collarStep : ContDiff ℝ ∞ collarStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)

theorem collarStep_zero {t : ℝ} (ht : t ≤ -1) : collarStep t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by change (t + 1) / 2 ≤ 0; linarith)

theorem collarStep_one {t : ℝ} (ht : 1 ≤ t) : collarStep t = 1 :=
  Real.smoothTransition.one_of_one_le (by change 1 ≤ (t + 1) / 2; linarith)

theorem deriv_collarStep_eq_zero_of_outside {t : ℝ} (ht : 1 < |t|) :
    deriv collarStep t = 0 := by
  rcases lt_abs.mp ht with h | h
  · have hz : collarStep =ᶠ[𝓝 t] fun _ => 1 :=
      Filter.mem_of_superset (Ioi_mem_nhds h) (fun _ hq => collarStep_one hq.le)
    exact ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hz).deriv
  · have hneg : t < -1 := by linarith
    have hz : collarStep =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.mem_of_superset (Iio_mem_nhds hneg) (fun _ hq => collarStep_zero hq.le)
    exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hz).deriv

theorem exists_deriv_collarStep_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |deriv collarStep t| ≤ C := by
  have hC : Continuous (fun t => |deriv collarStep t|) :=
    (contDiff_collarStep.continuous_deriv (by simp)).abs
  obtain ⟨t₀, hInside, hTop⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-1 : ℝ) 1).Nonempty from ⟨0, by norm_num, by norm_num⟩) hC.continuousOn
  refine ⟨|deriv collarStep t₀|, abs_nonneg _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (-1 : ℝ) 1
  · exact hTop ht
  · have hOut : 1 < |t| := lt_of_not_ge fun h => ht ((abs_le.mp h))
    rw [deriv_collarStep_eq_zero_of_outside hOut, abs_zero]
    exact abs_nonneg _

/-- A one-form blend across a transverse coordinate. -/
def collarOneFormBlend (ε : ℝ) (α β : E × ℝ → (E × ℝ) →L[ℝ] ℝ)
    (q : E × ℝ) : (E × ℝ) →L[ℝ] ℝ :=
  α q + collarStep (q.2 / ε) • (β q - α q)

theorem contDiff_collarOneFormBlend (ε : ℝ) {α β : E × ℝ → (E × ℝ) →L[ℝ] ℝ}
    (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ (collarOneFormBlend ε α β) :=
  hα.add ((contDiff_collarStep.comp (contDiff_snd.div_const ε)).smul (hβ.sub hα))

/-- Differentiating the blend produces only the wedge of the transverse
coordinate with the jump, so its normal component cannot create a singular curl. -/
theorem flatExterior_collarOneFormBlend (ε : ℝ)
    {α β : E × ℝ → (E × ℝ) →L[ℝ] ℝ} {q : E × ℝ}
    (hα : DifferentiableAt ℝ α q) (hβ : DifferentiableAt ℝ β q) (u v : E × ℝ) :
    flatExterior (collarOneFormBlend ε α β) q u v =
      (1 - collarStep (q.2 / ε)) * flatExterior α q u v +
      collarStep (q.2 / ε) * flatExterior β q u v +
      (deriv collarStep (q.2 / ε) / ε) * (u.2 * (β q v - α q v) - v.2 * (β q u - α q u)) := by
  let g := fun y : E × ℝ => collarStep (y.2 / ε)
  let d : E × ℝ →L[ℝ] ℝ := (deriv collarStep (q.2 / ε) / ε) • ContinuousLinearMap.snd ℝ E ℝ
  have hLin : HasFDerivAt (fun y : E × ℝ => y.2 / ε) (ε⁻¹ • ContinuousLinearMap.snd ℝ E ℝ) q := by
    have hS : HasFDerivAt (@Prod.snd E ℝ) (ContinuousLinearMap.snd ℝ E ℝ) q := hasFDerivAt_snd
    convert hS.const_mul ε⁻¹ using 1
    funext y
    simp [div_eq_inv_mul]
  have hG : HasFDerivAt g d q := by
    have h := (contDiff_collarStep.differentiable (by simp) (q.2 / ε)).hasDerivAt
    have h' := h.comp_hasFDerivAt q hLin
    convert h' using 1
    · rfl
    · simp [d, smul_smul, div_eq_mul_inv]
  have hF := (hα.hasFDerivAt.add (hG.smul (hβ.hasFDerivAt.sub hα.hasFDerivAt))).fderiv
  change fderiv ℝ (collarOneFormBlend ε α β) q = _ at hF
  unfold flatExterior
  rw [hF]
  change
    (fderiv ℝ α q u v + (g q * (fderiv ℝ β q u v - fderiv ℝ α q u v) +
      d u * (β q v - α q v))) -
    (fderiv ℝ α q v u + (g q * (fderiv ℝ β q v u - fderiv ℝ α q v u) +
      d v * (β q u - α q u))) = _
  change _ = (1 - g q) * (fderiv ℝ α q u v - fderiv ℝ α q v u) +
    g q * (fderiv ℝ β q u v - fderiv ℝ β q v u) +
    (deriv collarStep (q.2 / ε) / ε) * (u.2 * (β q v - α q v) - v.2 * (β q u - α q u))
  change
    (fderiv ℝ α q u v + (g q * (fderiv ℝ β q u v - fderiv ℝ α q u v) +
      ((deriv collarStep (q.2 / ε) / ε) * u.2) * (β q v - α q v))) -
    (fderiv ℝ α q v u + (g q * (fderiv ℝ β q v u - fderiv ℝ α q v u) +
      ((deriv collarStep (q.2 / ε) / ε) * v.2) * (β q u - α q u))) = _
  ring

/-- The transverse wedge sees only the covector's tangential part. -/
theorem transverse_wedge_eq_of_tangent (γ : (E × ℝ) →L[ℝ] ℝ) (u v : E × ℝ) :
    u.2 * γ v - v.2 * γ u = u.2 * γ (v.1, 0) - v.2 * γ (u.1, 0) := by
  have he (w : E × ℝ) : w = (w.1, 0) + w.2 • (0, (1 : ℝ)) := by
    rcases w with ⟨x, t⟩
    change (x, t) = (x + t • 0, 0 + t • (1 : ℝ))
    simp
  have hc (w : E × ℝ) : γ w = γ (w.1, 0) + w.2 * γ (0, 1) := by
    nth_rw 1 [he w]
    rw [map_add, map_smul, smul_eq_mul]
  rw [hc u, hc v]
  ring

end

end YauGap.Hodge
