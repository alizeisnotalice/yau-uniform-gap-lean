module

public import YauGap.Green.Divergence
public import YauGap.Green.Pullback

/-! # Compactly supported tests for the Laplacian in coordinates -/

@[expose] public noncomputable section

namespace YauGap.Green

open Geometry Filter Function Set
open scoped Topology ContDiff InnerProductSpace

variable {n : ℕ} {U : Set (E n)} {M : Set (E (n+2))} {X : E n → E (n+2)}
  {u : E n} {f g : E (n+2) → ℝ}

/-- Product rule in the parameter domain. -/
theorem divergence_smul {b : E n → ℝ} {B : E n → E n}
    (hb : DifferentiableAt ℝ b u) (hB : DifferentiableAt ℝ B u) :
    euclideanDivergence (fun y => b y • B y) u =
      b u * euclideanDivergence B u + fderiv ℝ b u (B u) := by
  have hprod (i : Fin n) : fderiv ℝ (fun y => b y • B y) u (coordinateVector i) i =
      b u * fderiv ℝ B u (coordinateVector i) i +
      fderiv ℝ b u (coordinateVector i) * B u i := by
    have h := hb.hasFDerivAt.smul hB.hasFDerivAt
    change HasFDerivAt (fun y => b y • B y) _ u at h
    exact congrArg (fun L : E n →L[ℝ] E n => L (coordinateVector i) i) h.fderiv
  have hrepr : ∑ i, B u i • coordinateVector i = B u :=
    (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (B u)
  have hsum : ∑ i, fderiv ℝ b u (coordinateVector i) * B u i = fderiv ℝ b u (B u) := by
    have h := congrArg (fun w => fderiv ℝ b u w) hrepr
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using h
  simp only [euclideanDivergence, hprod, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]

/-- The coordinate density of the vector field test times gradient. -/
def testField (U : Set (E n)) (X : E n → E (n+2)) (f g : E (n+2) → ℝ) (u : E n) : E n :=
  pullTest U X g u • (Area.jacobian X u • gradCoeffs X f u)

theorem testField_support (U : Set (E n)) (X : E n → E (n+2)) (f g : E (n+2) → ℝ) :
    tsupport (testField U X f g) ⊆ tsupport (pullTest U X g) :=
  tsupport_smul_subset_left _ (fun y => Area.jacobian X y • gradCoeffs X f y)

theorem smooth_testField (h : Patch M U X) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hs : tsupport (pullTest U X g) ⊆ U) : ContDiff ℝ ∞ (testField U X f g) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport (testField U X f g)
  · have hu := hs (testField_support U X f g hx)
    exact (pullTest_smooth h hg hs).contDiffAt.smul
      ((smooth_jacobian h hu).smul (smooth_gradCoeffs h hu hf))
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)


theorem divergence_testField (h : Patch M U X) (hu : u ∈ U)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    euclideanDivergence (testField U X f g) u =
      Area.jacobian X u * (g (X u) * localLaplacian X (f ∘ X) u +
        ⟪surfaceGradient M f (X u), surfaceGradient M g (X u)⟫_ℝ) := by
  have he := pullTest_eventually h hu g
  have hp : DifferentiableAt ℝ (pullTest U X g) u :=
    (((hg.comp_contDiffOn h.2.1).contDiffAt (h.1.mem_nhds hu)).differentiableAt
      (by simp)).congr_of_eventuallyEq he
  have hB : DifferentiableAt ℝ (fun y => Area.jacobian X y • gradCoeffs X f y) u :=
    ((smooth_jacobian h hu).smul (smooth_gradCoeffs h hu hf)).differentiableAt (by simp)
  unfold testField
  rw [divergence_smul hp hB, divergence_weighted_gradient h hu hf, he.eq_of_nhds,
    he.fderiv_eq, map_smul, smul_eq_mul, derivative_gradCoeffs h hu
      (hf.differentiable (by simp) _) (hg.differentiable (by simp) _), comp_apply]
  ring

end YauGap.Green
