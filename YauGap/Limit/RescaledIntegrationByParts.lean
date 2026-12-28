module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Removing the coordinate density from an intrinsic Hessian test -/

@[expose] public noncomputable section

namespace YauGap.Limit

open Filter Function Set MeasureTheory
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem weighted_test_derivative {f J : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ (fun y => f y / J y) x) (hJ : DifferentiableAt ℝ J x) (hJ₀ : J x ≠ 0) (v : E) :
    fderiv ℝ (fun y => f y / J y) x v * J x +
      (f x / J x) * fderiv ℝ J x v = fderiv ℝ f x v := by
  have hEq : (fun y => f y / J y * J y) =ᶠ[𝓝 x] f := by
    filter_upwards [hJ.continuousAt.eventually_ne hJ₀] with y hy
    exact div_mul_cancel₀ _ hy
  have hd := congrArg (fun L : E →L[ℝ] ℝ => L v)
    ((hf.hasFDerivAt.mul hJ.hasFDerivAt).fderiv)
  rw [(show ((fun y => f y / J y) * J) =ᶠ[𝓝 x] f from hEq).fderiv_eq] at hd
  simpa only [add_apply, smul_apply, smul_eq_mul, add_comm,
    mul_comm] using hd.symm

/-- The two integrations by parts in Euclidean coordinates. The first
identity is the weak first derivative with respect to coordinate volume.
The second is the covariant derivative of that covector, tested with
Riemannian volume density `J`. The latter retains both the Christoffel
term and the actual jump term. Testing it with `φ / J` removes the
derivatives of the volume density exactly. -/
theorem euclidean_hessian_test_of_weighted {Z : Type*} [MeasurableSpace E] [MeasurableSpace Z]
    (dx : Measure E) (m : Measure Z) (q : Z → E) (D : Set E)
    {w p J R Γ : E → ℝ} {S : Z → ℝ} (v : E)
    (hJ : ∀ x ∈ D, ContDiffAt ℝ ∞ J x) (hJ₀ : ∀ x ∈ D, J x ≠ 0)
    (hfirst : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
      (∫ x, w x * fderiv ℝ ψ x v ∂dx) = -(∫ x, p x * ψ x ∂dx))
    (hcov : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
      -(∫ x, p x * (fderiv ℝ ψ x v * J x + ψ x * fderiv ℝ J x v) ∂dx) -
          (∫ x, Γ x * ψ x * J x ∂dx) =
        (∫ x, R x * ψ x * J x ∂dx) - (∫ z, S z * ψ (q z) ∂m))
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (hs : tsupport φ ⊆ D) :
    (∫ x, w x * iteratedFDeriv ℝ 2 φ x ![v, v] ∂dx) =
      (∫ x, R x * φ x ∂dx) + (∫ x, Γ x * φ x ∂dx) -
        ∫ z, S z * (φ (q z) / J (q z)) ∂m := by
  let ψ : E → ℝ := fun x => φ x / J x
  have hψts : tsupport ψ ⊆ tsupport φ := by
    exact closure_mono (fun x hx hx₀ => hx (by simp [ψ, hx₀]))
  have hψcs : HasCompactSupport ψ :=
    hcs.of_isClosed_subset (isClosed_tsupport ψ) hψts
  have hψ : ContDiff ℝ ∞ ψ := by
    refine contDiff_iff_contDiffAt.mpr ?_
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact hφ.contDiffAt.div (hJ x (hs hx)) (hJ₀ x (hs hx))
    · have hloc : ∀ᶠ y in 𝓝 x, y ∉ tsupport φ := isClosed_tsupport φ |>.isOpen_compl.mem_nhds hx
      apply contDiffAt_const.congr_of_eventuallyEq (f := fun _ : E => (0 : ℝ))
      exact hloc.mono fun y hy => by simp [ψ, image_eq_zero_of_notMem_tsupport hy]
  have he (x : E) : fderiv ℝ ψ x v * J x + ψ x * fderiv ℝ J x v = fderiv ℝ φ x v := by
    by_cases hx : x ∈ tsupport φ
    · exact weighted_test_derivative
        ((hφ.contDiffAt.div (hJ x (hs hx)) (hJ₀ x (hs hx))).differentiableAt (by simp))
        ((hJ x (hs hx)).differentiableAt (by simp)) (hJ₀ x (hs hx)) v
    · have hψx : x ∉ tsupport ψ := fun h => hx (hψts h)
      simp [fderiv_of_notMem_tsupport ℝ hx, fderiv_of_notMem_tsupport ℝ hψx,
        image_eq_zero_of_notMem_tsupport hψx]
  have hvalue (x : E) : ψ x * J x = φ x := by
    by_cases hx : x ∈ tsupport φ
    · exact div_mul_cancel₀ _ (hJ₀ x (hs hx))
    · simp [ψ, image_eq_zero_of_notMem_tsupport hx]
  let dφ : E → ℝ := fun x => fderiv ℝ φ x v
  have hdφ : ContDiff ℝ ∞ dφ :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hdd (x : E) : fderiv ℝ dφ x v = iteratedFDeriv ℝ 2 φ x ![v, v] := by
    rw [iteratedFDeriv_two_apply]
    have h := ((hφ.fderiv_right (m := 1) (by simp)).differentiable_one x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) v x)
    have h' := congrArg (fun L : E →L[ℝ] ℝ => L v) h.fderiv
    simpa [dφ] using h'
  have hh := hfirst dφ hdφ (hcs.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hs)
  simp_rw [hdd] at hh
  have hc := hcov ψ hψ hψcs (hψts.trans hs)
  simp_rw [he, mul_assoc, hvalue] at hc
  change -(∫ x, p x * dφ x ∂dx) - (∫ x, Γ x * φ x ∂dx) =
    (∫ x, R x * φ x ∂dx) - (∫ z, S z * (φ (q z) / J (q z)) ∂m) at hc
  rw [hh]
  linarith

end YauGap.Limit
