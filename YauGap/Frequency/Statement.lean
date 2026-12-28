module

public import YauGap.Definitions
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Intrinsic and variational predicates for normal frequency selection -/

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace
open Set

namespace YauGap

variable {n : ℕ}

namespace Frequency

open MeasureTheory Filter
open scoped MeasureTheory Topology ENNReal

/-- The unnormalized area measure on the embedded hypersurface. -/
def dA (M : Set (E (n+2))) : Measure (E (n+2)) :=
  (μHE[n] : Measure (E (n+2))).restrict M

def mass (M : Set (E (n+2))) : ℝ := (dA M).real univ

def probability (M : Set (E (n+2))) : Measure (E (n+2)) :=
  ENNReal.ofReal (mass M)⁻¹ • dA M

def dV (n : ℕ) : Measure (E (n+2)) :=
  (μHE[n+1] : Measure (E (n+2))).restrict {x | ‖x‖ = 1}

-- Preserve the exact upstream numeral evidence used in the immutable Challenge.
attribute [local instance 2000] YauGap.metric._proof_1

def sphereGradient (f : E (n+2) → ℝ) (x : E (n+2)) : E (n+2) :=
  gradient f x - (@Inner.inner ℝ (E (n+2))
    (@InnerProductSpace.toInner ℝ (E (n+2)) Real.instRCLike
      (@PiLp.seminormedAddCommGroup
        (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2)
          (@AddMonoidWithOne.toNatCast ENNReal
            (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne))
          YauGap.metric._proof_1))
        (Fin (n+2)) (fun x => ℝ) fact_one_le_two_ennreal (Fin.fintype (n+2))
        (fun i => @NormedAddCommGroup.toSeminormedAddCommGroup ℝ Real.normedAddCommGroup))
      (@PiLp.innerProductSpace ℝ Real.instRCLike (Fin (n+2)) (Fin.fintype (n+2))
        (fun x => ℝ) (fun i => Real.normedAddCommGroup)
        (fun i => @RCLike.toInnerProductSpaceReal ℝ Real.instRCLike))) (gradient f x) x) • x

def Laplacian (M : Set (E (n+2))) (u b : E (n+2) → ℝ) : Prop :=
  ∀ U X, Patch M U X → ∀ a ∈ U, ∃ v : E n,
    fderiv ℝ X a v = tangent X a (contract X a X) ∧
    contract X a (u ∘ X) - fderiv ℝ (u ∘ X) a v = b (X a)

/-- An algebraic finite sum of smooth modes in the prescribed positive band,
with equality of their restrictions to M. -/
def InBand (M : Set (E (n+2))) (b : ℝ) (u : E (n+2) → ℝ) : Prop :=
  ∃ w ∈ Submodule.span ℝ {f : E (n+2) → ℝ | ContDiff ℝ ∞ f ∧
    ∃ l ∈ Ioc (0 : ℝ) b, Laplacian M f (fun x => -(l * f x))}, EqOn w u M

/-- The weak equation for z = (1 + s |M| N)⁻¹ u. The same smooth approximants
give the trace z on M and the bulk gradient G on the sphere. -/
def Robin (M : Set (E (n+2))) (s : ℝ) (u z : E (n+2) → ℝ) : Prop :=
  ∃ G : E (n+2) → E (n+2), MemLp G 2 (dV n) ∧
    (∃ a : ℕ → E (n+2) → ℝ, (∀ k, ContDiff ℝ ∞ (a k)) ∧
      Tendsto (fun k => ∫ x, (a k x - z x)^2 ∂dA M) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ x, ‖sphereGradient (a k) x - G x‖^2 ∂dV n) atTop (𝓝 0)) ∧
    ∀ φ : E (n+2) → ℝ, ContDiff ℝ ∞ φ →
      s * mass M * (∫ x, (@Inner.inner ℝ (E (n+2))
    (@InnerProductSpace.toInner ℝ (E (n+2)) Real.instRCLike
      (@PiLp.seminormedAddCommGroup
        (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2)
          (@AddMonoidWithOne.toNatCast ENNReal
            (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne))
          YauGap.metric._proof_1))
        (Fin (n+2)) (fun x => ℝ) fact_one_le_two_ennreal (Fin.fintype (n+2))
        (fun i => @NormedAddCommGroup.toSeminormedAddCommGroup ℝ Real.normedAddCommGroup))
      (@PiLp.innerProductSpace ℝ Real.instRCLike (Fin (n+2)) (Fin.fintype (n+2))
        (fun x => ℝ) (fun i => Real.normedAddCommGroup)
        (fun i => @RCLike.toInnerProductSpaceReal ℝ Real.instRCLike))) (G x) (sphereGradient φ x)) ∂dV n) =
        ∫ x, (u x - z x) * φ x ∂dA M

/-- In the defect integral v represents (-Δ - n/2)u. With a centered u,
Green's formula identifies this integral with the centered quadratic form. -/
def Selected (M : ℕ → Set (E (n+2))) : Prop :=
  ∃ s : ℕ → ℝ, ∃ u v z : ℕ → E (n+2) → ℝ,
    (∀ i, 0 < s i ∧ ContDiff ℝ ∞ (u i) ∧ ContDiff ℝ ∞ (v i) ∧ ContDiff ℝ ∞ (z i) ∧
      (∫ x, u i x ∂probability (M i)) = 0 ∧ (∫ x, (u i x)^2 ∂probability (M i)) = 1 ∧
      InBand (M i) (3*(n:ℝ)/4) (u i) ∧
      Laplacian (M i) (u i) (fun x => -(v i x + (n:ℝ)/2 * u i x)) ∧
      Robin (M i) (s i) (u i) (z i)) ∧
    Tendsto (fun i => ∫ x, u i x * v i x ∂probability (M i)) atTop (𝓝 0) ∧
    Tendsto (fun i => ∫ x, (2*z i x - u i x)^2 ∂probability (M i)) atTop (𝓝 0) ∧
    Tendsto (fun i => ∫ x, (v i x)^2 ∂probability (M i)) atTop (𝓝 0)

end Frequency
end YauGap
