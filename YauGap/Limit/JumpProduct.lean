module

public import YauGap.Geometry.ReillyChartDivergence
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Product rules for weak covector tests in a regular chart -/

@[expose] public noncomputable section

namespace YauGap.Limit

open YauGap.Geometry
open scoped InnerProductSpace

variable {n m : ℕ}

/-- Multiplication by a scalar test contributes the derivative of the
test in the tangent field direction. This chart formula works also for
an immersion in positive codimension. -/
theorem chartDivergence_smul_along {X V : LocalModel n → LocalModel m} {x : LocalModel n}
    {f : LocalModel n → ℝ}
    (himm : Function.Injective (fderiv ℝ X x))
    (hV : DifferentiableAt ℝ V x) (hf : DifferentiableAt ℝ f x)
    (u : LocalModel n) (hu : V x = fderiv ℝ X x u) :
    chartDivergence X (fun y => f y • V y) x =
      f x * chartDivergence X V x + fderiv ℝ f x u := by
  let g := Area.chartGram X x
  let w (i : Fin n) := coordinateVector i
  let D := fderiv ℝ X x
  have hD : ∀ i : Fin n, fderiv ℝ (fun y => f y • V y) x (w i) =
      f x • fderiv ℝ V x (w i) + fderiv ℝ f x (w i) • V x := by
    intro i
    exact congrArg (fun L : LocalModel n →L[ℝ] LocalModel m => L (w i))
      (hf.hasFDerivAt.smul hV.hasFDerivAt).fderiv
  have hmain (A : Fin n → Fin n → ℝ) :
      metricTrace g (fun i j => f x * A i j) = f x * metricTrace g A := by
    unfold metricTrace
    simp only [smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hgrad : metricTrace g (fun i j => fderiv ℝ f x (w i) * ⟪D u, D (w j)⟫_ℝ) =
      fderiv ℝ f x u := by
    calc
      _ = ∑ i, fderiv ℝ f x (w i) * ∑ j, g⁻¹ i j * ⟪D u, D (w j)⟫_ℝ := by
        unfold metricTrace
        simp only [smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, fderiv ℝ f x (w i) * u i := by
        exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·)
          (inverseGram_inner_tangent_coordinate himm u i)
      _ = _ := by
        have hv := congrArg (fderiv ℝ f x)
          ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr u)
        simpa [w, coordinateVector, EuclideanSpace.basisFun_repr, mul_comm] using hv
  change metricTrace g (fun i j => ⟪fderiv ℝ (fun y => f y • V y) x (w i), D (w j)⟫_ℝ) =
    f x * metricTrace g (fun i j => ⟪fderiv ℝ V x (w i), D (w j)⟫_ℝ) + fderiv ℝ f x u
  simp_rw [hD, inner_add_left, real_inner_smul_left, metricTrace_add]
  have hu' : V x = D u := hu
  rw [hmain, hu']
  exact congrArg (_ + ·) hgrad

/-- The actual coordinate expression of the flux used in the covariant
weak Hessian test. The sign of the jump is supplied separately by the
two-sided divergence theorem. -/
theorem chartDivergence_covector_test {X V : LocalModel n → LocalModel m} {x : LocalModel n}
    {p φ : LocalModel n → ℝ}
    (himm : Function.Injective (fderiv ℝ X x)) (hV : DifferentiableAt ℝ V x)
    (hp : DifferentiableAt ℝ p x) (hφ : DifferentiableAt ℝ φ x)
    (u : LocalModel n) (hu : V x = fderiv ℝ X x u)
    {R Γ : ℝ} (hR : fderiv ℝ p x u = R + Γ) :
    chartDivergence X (fun y => (p y * φ y) • V y) x =
      R * φ x + Γ * φ x + p x * (fderiv ℝ φ x u + φ x * chartDivergence X V x) := by
  rw [chartDivergence_smul_along (f := fun y => p y * φ y) himm hV (hp.mul hφ) u hu]
  have hd := congrArg (fun L : LocalModel n →L[ℝ] ℝ => L u)
    (hp.hasFDerivAt.mul hφ.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => p y * φ y) x u = _ at hd
  rw [hd]
  simp only [add_apply, smul_apply, smul_eq_mul, hR]
  ring

end YauGap.Limit
