module

public import YauGap.Geometry.LocalImmersion
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Integration of a compactly supported divergence in Euclidean coordinates -/

@[expose] public noncomputable section

namespace YauGap.Green

open MeasureTheory Set Geometry
open scoped ContDiff

variable {n : ℕ}

/-- A compactly supported C¹ function has zero integral of every directional derivative. -/
theorem integral_partial_zero {g : LocalModel n → ℝ}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (v : LocalModel n) :
    (∫ x, fderiv ℝ g x v) = 0 := by
  have hd : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hI : Integrable (fun x => fderiv ℝ g x v) volume :=
    hd.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have hgI : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport hc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => (1 : ℝ)) (g := g) (v := v)
    (by simp) (by simpa only [one_mul] using hI) (by simpa only [one_mul] using hgI)
    (fun _ _ => differentiableAt_const _) (fun _ _ => hg.differentiable (by simp) _)
  simpa using h

/-- Coordinate divergence in the canonical orthonormal frame. -/
def euclideanDivergence (B : LocalModel n → LocalModel n) (x : LocalModel n) : ℝ :=
  ∑ i, fderiv ℝ B x (coordinateVector i) i

theorem euclideanDivergence_off {B : LocalModel n → LocalModel n} {x : LocalModel n}
    (hx : x ∉ tsupport B) : euclideanDivergence B x = 0 := by
  simp [euclideanDivergence, fderiv_of_notMem_tsupport ℝ hx]

theorem integral_divergence_zero {B : LocalModel n → LocalModel n}
    (hB : ContDiff ℝ 1 B) (hc : HasCompactSupport B) :
    (∫ x, euclideanDivergence B x) = 0 := by
  let L (i : Fin n) : LocalModel n →L[ℝ] ℝ := EuclideanSpace.proj i
  let g (i : Fin n) := L i ∘ B
  have hg (i) : ContDiff ℝ 1 (g i) := (L i).contDiff.comp hB
  have hcg (i) : HasCompactSupport (g i) := hc.comp_left (map_zero (L i))
  have he (i : Fin n) (x) :
      fderiv ℝ B x (coordinateVector i) i = fderiv ℝ (g i) x (coordinateVector i) := by
    have h := (L i).comp_hasFDerivAt ((hB.differentiable (by simp) x).hasFDerivAt)
    rw [show fderiv ℝ (g i) x = (L i).comp (fderiv ℝ B x) from h.fderiv]
    rfl
  simp_rw [euclideanDivergence, he]
  have hI (i : Fin n) : Integrable (fun x => fderiv ℝ (g i) x (coordinateVector i)) volume :=
    (((hg i).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((hcg i).fderiv_apply ℝ (coordinateVector i))
  rw [integral_finsetSum _ (fun i _ => hI i)]
  exact Finset.sum_eq_zero fun i _ => integral_partial_zero (hg i) (hcg i) _

end YauGap.Green
