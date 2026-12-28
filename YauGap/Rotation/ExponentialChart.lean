module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

open NormedSpace Filter
open scoped Topology ContDiff

namespace YauGap.Rotation

noncomputable section

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

theorem contDiffAt_banach_exp_zero :
    ContDiffAt ℝ 2 (exp : B → B) 0 :=
  (analyticAt_exp_of_mem_ball (𝕂 := ℝ) (0 : B)
    (Metric.mem_eball_self (expSeries_radius_pos ℝ B))).contDiffAt

/-- The local logarithm obtained as the twice differentiable inverse of the exponential. -/
def localExpInverse (B : Type*) [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B] : B → B :=
  HasStrictFDerivAt.localInverse (exp : B → B) (ContinuousLinearEquiv.refl ℝ B) 0
    hasStrictFDerivAt_exp_zero

@[simp]
theorem localExpInverse_one : localExpInverse B 1 = 0 := by
  have h := (contDiffAt_banach_exp_zero (B := B)).localInverse_apply_image
    (f' := ContinuousLinearEquiv.refl ℝ B) hasFDerivAt_exp_zero (by decide)
  simpa only [localExpInverse, ContDiffAt.localInverse, exp_zero] using h

theorem contDiffAt_localExpInverse_one : ContDiffAt ℝ 2 (localExpInverse B) 1 := by
  have h := (contDiffAt_banach_exp_zero (B := B)).to_localInverse
    (f' := ContinuousLinearEquiv.refl ℝ B) hasFDerivAt_exp_zero (by decide)
  simpa only [localExpInverse, ContDiffAt.localInverse, exp_zero] using h

theorem eventually_localExpInverse_left :
    ∀ᶠ A in 𝓝 (0 : B), localExpInverse B (exp A) = A :=
  (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := B)).eventually_left_inverse
    (f' := ContinuousLinearEquiv.refl ℝ B)

theorem eventually_localExpInverse_right :
    ∀ᶠ U in 𝓝 (1 : B), exp (localExpInverse B U) = U := by
  have h := (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := B)).eventually_right_inverse
    (f' := ContinuousLinearEquiv.refl ℝ B)
  rw [exp_zero] at h
  exact h

/-- Close to the identity, the local logarithm of a unitary element is skew-adjoint. -/
theorem eventually_localExpInverse_skew_of_unitary [StarRing B] [ContinuousStar B] :
    ∀ᶠ U in 𝓝 (1 : B), U ∈ unitary B →
      star (localExpInverse B U) = -(localExpInverse B U) := by
  let : NormedAlgebra ℚ B := .restrictScalars ℚ ℝ _
  have hcont := (contDiffAt_localExpInverse_one (B := B)).continuousAt.tendsto
  rw [localExpInverse_one] at hcont
  have hstar : Tendsto ((star : B → B) ∘ localExpInverse B) (𝓝 1) (𝓝 0) := by
    have h : Tendsto (star : B → B) (𝓝 0) (𝓝 0) := by
      simpa only [star_zero] using (continuous_star.continuousAt (x := (0 : B))).tendsto
    exact h.comp hcont
  have hneg : Tendsto ((fun U : B ↦ -U) ∘ localExpInverse B) (𝓝 1) (𝓝 0) := by
    have h : Tendsto (fun U : B ↦ -U) (𝓝 0) (𝓝 0) := by
      simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : B))).tendsto
    exact h.comp hcont
  filter_upwards [eventually_localExpInverse_right (B := B),
    hstar.eventually (eventually_localExpInverse_left (B := B)),
    hneg.eventually (eventually_localExpInverse_left (B := B))] with U hU hLs hLn hunit
  let A := localExpInverse B U
  change localExpInverse B (exp (star A)) = star A at hLs
  change localExpInverse B (exp (-A)) = -A at hLn
  change star A = -A
  have hExpU : exp A = U := hU
  have hExpNeg : exp (-A) * U = 1 := by
    rw [← hExpU, ← exp_add_of_commute (Commute.refl A).neg_left, neg_add_cancel, exp_zero]
  have hEq : exp (star A) = exp (-A) := by
    rw [← star_exp, hExpU]
    calc
      star U = (exp (-A) * U) * star U := by rw [hExpNeg, one_mul]
      _ = exp (-A) := by rw [mul_assoc, (Unitary.mem_iff.mp hunit).2, mul_one]
  rw [← hLs, hEq, hLn]

/-- A uniform neighbourhood of the identity on which the logarithm parametrizes unitary
elements by skew-adjoint generators. -/
theorem exists_unitary_exp_chart_radius [StarRing B] [ContinuousStar B] :
    ∃ ε > 0, ∀ U : B, ‖U - 1‖ < ε → U ∈ unitary B →
      exp (localExpInverse B U) = U ∧
        star (localExpInverse B U) = -(localExpInverse B U) := by
  have h : ∀ᶠ U in 𝓝 (1 : B), U ∈ unitary B →
      exp (localExpInverse B U) = U ∧
        star (localExpInverse B U) = -(localExpInverse B U) := by
    filter_upwards [eventually_localExpInverse_right (B := B),
      eventually_localExpInverse_skew_of_unitary (B := B)] with U he hs hu
    exact ⟨he, hs hu⟩
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff_ball.mp h
  exact ⟨ε, hε, fun U hU ↦ he U (by simpa only [Metric.mem_ball, dist_eq_norm] using hU)⟩

end

end YauGap.Rotation
