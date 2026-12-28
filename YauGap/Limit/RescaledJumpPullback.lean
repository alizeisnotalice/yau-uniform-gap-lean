module

public import YauGap.Limit.RescaledPullback
public import YauGap.Geometry.ReillyOutwardNormal
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public noncomputable section

open scoped ENNReal InnerProductSpace MeasureTheory
open Filter Function InnerProductSpace MeasureTheory Set

namespace YauGap.Limit

open Geometry Separation

variable {n : ℕ} {M : Set (E (n + 2))} {c : Round n → Bool}

/-- The geometric outward sphere normal has a globally Borel representative for the
actual area measure, obtained by extending its continuous restriction to the interface. -/
theorem exists_measurable_outwardSphereNormal (hM : Hypersurface M)
    (hc : GlobalSides (wall M) c) :
    ∃ ν : E (n + 2) → E (n + 2), Measurable ν ∧ EqOn ν (outwardSphereNormal M c) M := by
  classical
  let ν := M.piecewise (outwardSphereNormal M c) 0
  refine ⟨ν, ?_, ?_⟩
  · exact (continuousOn_outwardSphereNormal hM hc).measurable_piecewise
      continuousOn_const hM.1.measurableSet
  · intro q hq
    exact piecewise_eq_of_mem M _ _ hq

/-- The actual area change in the directional jump test cancels the factor from the
physical volume Jacobian. The normalization is κ/(σ r^(n-1)) for physical area
κ times the Hausdorff interface area. -/
theorem integral_rescaled_directionalJump
    {Y : E (n + 1) → E (n + 2)} {Q : E (n + 2) → E (n + 1)}
    (hY : Measurable Y) (hQ : Measurable Q) (hL : LeftInverse Q Y)
    {K : Set (E (n + 1))} (hYK : MeasurableSet (Y '' K))
    {A : E (n + 1) → E (n + 1) →L[ℝ] E (n + 2)}
    {r κ σ : ℝ} (hr : 0 < r) (hκ : 0 ≤ κ) (hσ : 0 < σ) (hn : 1 ≤ n)
    (hDer : ∀ x ∈ K, fderiv ℝ Y x = r • A x)
    {ν : E (n + 2) → E (n + 2)} (hν : Measurable ν)
    {V ψ : E (n + 1) → ℝ} (hV : Measurable V) (hψ : Measurable ψ)
    (v : E (n + 1)) (hAv : Measurable (fun x => A x v)) :
    (∫ q in Y '' K, ψ (Q q) *
      (((κ / σ) * V (Q q)) * ⟪fderiv ℝ Y (Q q) v, ν q⟫_ℝ ^ 2) ∂surfaceMeasure M) =
      r ^ (n + 1) *
        (∫ x, ψ x * (V x * ⟪v, ContinuousLinearMap.adjoint (A x) (ν (Y x))⟫_ℝ ^ 2)
          ∂rescaledSphereArea (surfaceMeasure M) Y Q K (ENNReal.ofReal (κ / (σ * r ^ (n - 1))))) := by
  let F (x : E (n + 1)) := ψ x * (V x * ⟪v, ContinuousLinearMap.adjoint (A x) (ν (Y x))⟫_ℝ ^ 2)
  have hF : Measurable F := by
    simp only [F, ContinuousLinearMap.adjoint_inner_right]
    exact hψ.mul (hV.mul ((hAv.inner (hν.comp hY)).pow_const (2 : ℕ)))
  have hScale : r ^ (n + 1) * (κ / (σ * r ^ (n - 1))) = κ / σ * r ^ 2 := by
    rw [show n + 1 = n - 1 + 2 by omega, pow_add]
    field_simp
  change _ = r ^ (n + 1) *
    ∫ x, F x ∂rescaledSphereArea (surfaceMeasure M) Y Q K (ENNReal.ofReal (κ / (σ * r ^ (n - 1))))
  rw [integral_rescaledSphereArea hQ hF, ENNReal.toReal_ofReal (by positivity),
    ← mul_assoc, hScale, ← integral_const_mul]
  refine setIntegral_congr_fun hYK ?_
  rintro _ ⟨x, hx, rfl⟩
  change ψ (Q (Y x)) * (((κ / σ) * V (Q (Y x))) *
    ⟪fderiv ℝ Y (Q (Y x)) v, ν (Y x)⟫_ℝ ^ 2) = κ / σ * r ^ 2 * F (Q (Y x))
  rw [hL x, hDer x hx, smul_apply, real_inner_smul_left]
  simp only [F, ContinuousLinearMap.adjoint_inner_right]
  ring

end YauGap.Limit
