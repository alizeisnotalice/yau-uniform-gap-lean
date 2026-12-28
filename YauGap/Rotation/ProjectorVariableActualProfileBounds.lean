module

public import YauGap.Rotation.ProjectorVariableActualC1CompFinite
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Support

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
namespace YauGap.Rotation

/-- A genuinely smooth compactly supported scalar profile admits the
Lipschitz and first derivative constants required by the piecewise C¹ receiver. -/
theorem projectorVariable_profile_bounds {g:ℝ → ℝ} (hg:ContDiff ℝ ∞ g)
    (hC:HasCompactSupport g) :
    ∃ L L':ℝ≥0,LipschitzWith L g ∧ LipschitzWith L' (deriv g) ∧ ∀t,‖deriv g t‖≤(L:ℝ) := by
  have hD:ContDiff ℝ ∞ (deriv g):=ContDiff.deriv' (by simpa using hg)
  have hD2:ContDiff ℝ ∞ (deriv (deriv g)):=ContDiff.deriv' (by simpa using hD)
  obtain ⟨A,hA⟩:=hD.continuous.bounded_above_of_compact_support hC.deriv
  obtain ⟨B,hB⟩:=hD2.continuous.bounded_above_of_compact_support hC.deriv.deriv
  let L:ℝ≥0:=⟨max 0 A,le_max_left _ _⟩
  let L':ℝ≥0:=⟨max 0 B,le_max_left _ _⟩
  have hA' t:‖deriv g t‖≤(L:ℝ):=(hA t).trans (le_max_right _ _)
  have hB' t:‖deriv (deriv g) t‖≤(L':ℝ):=(hB t).trans (le_max_right _ _)
  exact ⟨L,L',lipschitzWith_of_nnNorm_deriv_le (hg.differentiable (by simp)) (fun t=>hA' t),
    lipschitzWith_of_nnNorm_deriv_le (hD.differentiable (by simp)) (fun t=>hB' t),hA'⟩

end YauGap.Rotation
