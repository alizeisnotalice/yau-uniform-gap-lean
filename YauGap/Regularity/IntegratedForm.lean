module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Integrating a continuous coefficient against two components of L² data -/

@[expose] public noncomputable section

namespace YauGap.Regularity

open MeasureTheory ContinuousLinearMap Filter
open scoped ENNReal

variable {K V : Type} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [CompactSpace K] [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Bilin (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V →L[ℝ] V →L[ℝ] ℝ

def scaleComponent (L : V →L[ℝ] ℝ) : ℝ →L[ℝ] V →L[ℝ] ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight L

/-- Integrate one entry of a coefficient matrix. The choice of projections
allows the same operation for the value and all partial derivatives. -/
def integratedForm (μ : Measure K) [IsFiniteMeasure μ] (L R : V →L[ℝ] ℝ) :
    C(K, ℝ) →L[ℝ] Bilin (Lp V 2 μ) :=
  let M := (scaleComponent L).holderL μ ∞ 2 2
  let D := (scaleComponent R).lpPairing μ 2 2
  (D.postcomp (Lp V 2 μ)).comp (M.comp (ContinuousMap.toLp ∞ μ ℝ))

theorem integratedForm_apply (μ : Measure K) [IsFiniteMeasure μ] (L R : V →L[ℝ] ℝ)
    (A : C(K, ℝ)) (u v : Lp V 2 μ) :
    integratedForm μ L R A u v = ∫ x, A x * L (u x) * R (v x) ∂μ := by
  let B := scaleComponent L
  let D := scaleComponent R
  let a := ContinuousMap.toLp ∞ μ ℝ A
  change D.lpPairing μ 2 2 (B.holder 2 a u) v = _
  rw [lpPairing_eq_integral]
  have ha : a =ᵐ[μ] A := ContinuousMap.coeFn_toLp μ A
  have he : B.holder 2 a u =ᵐ[μ] fun x => B (a x) (u x) := B.coeFn_holder a u
  apply integral_congr_ae
  filter_upwards [he, ha] with x hx hax
  rw [hx, hax]
  rfl

end YauGap.Regularity
