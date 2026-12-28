module

public import YauGap.Hodge.WeakHessianJump
public import YauGap.Hodge.BulkPairBound

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Separation

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n→Bool}

/-- The trace of the actual regular Hessian is the common interior
Laplacian, including a nonzero compensated Poisson source. -/
theorem actual_regularHessian_trace_constant (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    (s : Bool) {f : LocalAmbient n→ℝ}
    (hf : ∀ q∈closure (region M c s),ContDiffAt ℝ ∞ f q)
    (hE : ∀ q∈closure (region M c s),∀ᶠ y in 𝓝 q,fderiv ℝ f y y=0)
    {d : ℝ} (hL : ∀ q∈region M c s,Laplacian.laplacian f q=d)
    {q : LocalAmbient n} (hq : q∈region M c s) :
    traceCLM n (covariantDerivative (gradient f) q)=d := by
  rw [← sphereDivergence_radial_eq_traceCovariant,sphereDivergence_eq_ambient_sub,
    fderiv_radialTangentField_self,inner_zero_left,sub_zero]
  exact chamber_ambientDivergence_eq_const hM hc s hf hE hL hq

end YauGap.Hodge
