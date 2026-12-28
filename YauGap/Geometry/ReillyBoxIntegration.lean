module

public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

open scoped BigOperators
open MeasureTheory Set

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

/-- The fundamental theorem for a coordinate derivative on a closed parameter box.
The positive face is the one with the larger value of the distinguished coordinate. -/
theorem integral_box_partial_eq_faces
    {a b : Fin (n + 1) → ℝ} (hab : a ≤ b) (i : Fin (n + 1))
    {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 f x) :
    (∫ x in Icc a b, fderiv ℝ f x (Pi.single i 1)) =
      (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f (Fin.insertNth i (b i) y)) -
        ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f (Fin.insertNth i (a i) y) := by
  classical
  let U (j : Fin (n + 1)) : (Fin (n + 1) → ℝ) → ℝ := if j = i then f else 0
  let DU (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
    if j = i then fderiv ℝ f x else 0
  have hU (j : Fin (n + 1)) : ContinuousOn (U j) (Icc a b) := by
    by_cases h : j = i
    · simp only [U, ite_eq_left h]
      exact fun x hx => (hf x hx).continuousAt.continuousWithinAt
    · simp only [U, ite_eq_right h]
      exact continuousOn_const
  have hDU (x : Fin (n + 1) → ℝ)
      (hx : x ∈ (Set.pi Set.univ fun j => Ioo (a j) (b j)) \ (∅ : Set (Fin (n + 1) → ℝ)))
      (j : Fin (n + 1)) : HasFDerivAt (U j) (DU j x) x := by
    have hxbox : x ∈ Icc a b :=
      ⟨fun k => ((Set.mem_pi.mp hx.1) k (Set.mem_univ k)).1.le,
        fun k => ((Set.mem_pi.mp hx.1) k (Set.mem_univ k)).2.le⟩
    by_cases h : j = i
    · simpa [U, DU, h] using (hf x hxbox).differentiableAt_one.hasFDerivAt
    · simp only [U, DU, ite_eq_right h]
      exact hasFDerivAt_zero x
  have hsum (x : Fin (n + 1) → ℝ) :
      (∑ j, DU j x (Pi.single j 1)) = fderiv ℝ f x (Pi.single i 1) := by
    rw [Finset.sum_eq_single i]
    · simp [DU]
    · intro j _ hji
      simp [DU, hji]
    · simp
  have hI : IntegrableOn (fun x => ∑ j, DU j x (Pi.single j 1)) (Icc a b) := by
    simp_rw [hsum]
    suffices hC : ContinuousOn (fun x => fderiv ℝ f x (Pi.single i 1)) (Icc a b) from
      hC.integrableOn_Icc
    intro x hx
    exact (((hf x hx).continuousAt_fderiv (by norm_num)).clm_apply
      continuousAt_const).continuousWithinAt
  have h := integral_divergence_of_hasFDerivAt_off_countable' a b hab U DU ∅ countable_empty
    hU hDU hI
  simp_rw [hsum] at h
  rw [Finset.sum_eq_single i] at h
  · simpa [U] using h
  · intro j _ hji
    simp [U, hji]
  · simp

/-- A local integration-by-parts identity retaining both signed box-face contributions. -/
theorem integral_box_partial_product
    {a b : Fin (n + 1) → ℝ} (hab : a ≤ b) (i : Fin (n + 1))
    {f g : (Fin (n + 1) → ℝ) → ℝ}
    (hf : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 f x)
    (hg : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 g x) :
    (∫ x in Icc a b,
      f x * fderiv ℝ g x (Pi.single i 1) + g x * fderiv ℝ f x (Pi.single i 1)) =
      (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        f (Fin.insertNth i (b i) y) * g (Fin.insertNth i (b i) y)) -
        ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          f (Fin.insertNth i (a i) y) * g (Fin.insertNth i (a i) y) := by
  have hprod : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (fun y => f y * g y) x :=
    fun x hx => (hf x hx).mul (hg x hx)
  rw [← integral_box_partial_eq_faces hab i hprod]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have h := congrArg (fun L : (Fin (n + 1) → ℝ) →L[ℝ] ℝ => L (Pi.single i 1))
    ((hf x hx).differentiableAt_one.hasFDerivAt.mul
      (hg x hx).differentiableAt_one.hasFDerivAt).fderiv
  exact h.symm

end

end YauGap.Geometry
