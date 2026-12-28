module

public import YauGap.Rellich.Overlap
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Approximation using a finite family of averages

For an energy bounded family and a chosen tolerance, finitely many local
averages being small forces the square norm to be small. This form allows
different charts to use different radii. -/

@[expose] public noncomputable section

namespace YauGap.Rellich

open MeasureTheory Set Filter Poincare

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {F : (X → ℝ) → Prop} {energy : (X → ℝ) → ℝ} {U V : Set X}

/-- Small values of finitely many means control the square norm under an energy bound. -/
def FiniteMeans (μ : Measure X) (F : (X → ℝ) → Prop)
    (energy : (X → ℝ) → ℝ) (U : Set X) : Prop :=
  ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ∃ s : Finset (Set X), ∃ δ : ℝ, 0 < δ ∧
    ∀ f, F f → energy f ≤ B → (∀ S ∈ s, |center μ S f| ≤ δ) →
      (∫ x in U, (f x)^2 ∂μ) ≤ ε

lemma exists_small_square {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ C * δ^2 ≤ ε := by
  have h : 0 < ε / (C + 1) := by positivity
  refine ⟨Real.sqrt (ε / (C+1)), Real.sqrt_pos.2 h, ?_⟩
  rw [Real.sq_sqrt h.le]
  exact (mul_le_mul_of_nonneg_right (show C ≤ C+1 by linarith) h.le).trans_eq
    (mul_div_cancel₀ ε (by positivity : C+1 ≠ 0))

omit [IsFiniteMeasure μ] in
theorem FiniteMeans.mono (h : FiniteMeans μ F energy U)
    (hi : ∀ f, F f → Integrable (fun x => f x ^ 2) μ) (hVU : V ⊆ U) :
    FiniteMeans μ F energy V := by
  intro B hB ε hε
  obtain ⟨s, δ, hδ, hctrl⟩ := h B hB ε hε
  refine ⟨s, δ, hδ, fun f hf he ha => ?_⟩
  exact (setIntegral_mono_set (hi f hf).integrableOn
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hVU)).trans
    (hctrl f hf he ha)

theorem FiniteMeans.empty (μ : Measure X) (F : (X → ℝ) → Prop)
    (energy : (X → ℝ) → ℝ) : FiniteMeans μ F energy ∅ := by
  intro B _ ε hε
  refine ⟨∅, 1, one_pos, fun _ _ _ _ => ?_⟩
  simpa only [setIntegral_empty] using hε.le

theorem FiniteMeans.union (hU : FiniteMeans μ F energy U) (hV : FiniteMeans μ F energy V)
    (hVm : MeasurableSet V) (hi : ∀ f, F f → Integrable f μ ∧ Integrable (fun x => f x ^ 2) μ) :
    FiniteMeans μ F energy (U ∪ V) := by
  classical
  intro B hB ε hε
  obtain ⟨s, δ, hδ, hs⟩ := hU B hB (ε/2) (half_pos hε)
  obtain ⟨t, γ, hγ, ht⟩ := hV B hB (ε/2) (half_pos hε)
  refine ⟨s ∪ t, min δ γ, lt_min hδ hγ, fun f hf he hm => ?_⟩
  have h1 := hs f hf he (fun S hS => (hm S (Finset.mem_union.mpr (Or.inl hS))).trans
    (min_le_left _ _))
  have h2 := ht f hf he (fun S hS => (hm S (Finset.mem_union.mpr (Or.inr hS))).trans
    (min_le_right _ _))
  have h := errorSq_union_le (hi f hf).1 (hi f hf).2 U hVm 0
  simp only [errorSq, sub_zero] at h
  exact h.trans ((add_le_add h1 h2).trans_eq (add_halves ε))

theorem finiteMeans_of_compact [TopologicalSpace X] (hc : IsCompact U)
    (hi : ∀ f, F f → Integrable f μ ∧ Integrable (fun x => f x ^ 2) μ)
    (hloc : ∀ x ∈ U, ∃ O, IsOpen O ∧ x ∈ O ∧ MeasurableSet (U ∩ O) ∧
      FiniteMeans μ F energy (U ∩ O)) :
    FiniteMeans μ F energy U := by
  classical
  choose O ho hmem hm hg using (show ∀ x : U,
    ∃ O, IsOpen O ∧ x.val ∈ O ∧ MeasurableSet (U ∩ O) ∧ FiniteMeans μ F energy (U ∩ O)
      from fun x => hloc x x.property)
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover O ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hmem _⟩)
  have hfinite (t : Finset U) : FiniteMeans μ F energy (⋃ i ∈ t, U ∩ O i) := by
    induction t using Finset.induction_on with
    | empty =>
      simpa only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] using
        FiniteMeans.empty μ F energy
    | @insert i t _ ih =>
      rw [Finset.set_biUnion_insert, union_comm]
      exact ih.union (hg i) (hm i) hi
  apply (hfinite s).mono (fun f hf => (hi f hf).2)
  intro x hx
  obtain ⟨i, hi', hxO⟩ := mem_iUnion₂.mp (hs hx)
  exact mem_iUnion₂.mpr ⟨i, hi', hx, hxO⟩

/-- Uniform local variance estimates imply finite approximation. The number of
sets can grow, while the overlap bound is fixed through all refinements. -/
theorem finiteMeans_of_variance_cover
    (hU : MeasurableSet U) (density : (X → ℝ) → X → ℝ)
    (hi : ∀ f, F f → Integrable f μ ∧ Integrable (fun x => f x ^ 2) μ)
    (hd : ∀ f, F f → Integrable (density f) μ ∧
      (∀ x, 0 ≤ density f x) ∧ (∫ x, density f x ∂μ) = energy f)
    (N : ℕ) (hcover : ∀ η : ℝ, 0 < η → ∃ (s : Finset ι) (A : ι → Set X),
        (∀ i ∈ s, MeasurableSet (A i) ∧ 0 < μ.real (A i)) ∧
        (∀ x ∈ U, ∃ i ∈ s, x ∈ A i) ∧
        (∀ t : Finset ι, t ⊆ s → ∀ x, (∀ i ∈ t, x ∈ A i) → t.card ≤ N) ∧
        ∀ i ∈ s, ∀ f, F f → errorSq μ (A i) f (center μ (A i) f) ≤
          η * ∫ x in A i, density f x ∂μ) :
    FiniteMeans μ F energy U := by
  classical
  intro B hB ε hε
  obtain ⟨q, hq, hq'⟩ := exists_small_square
    (show 0 ≤ (N : ℝ) * B by positivity) (half_pos hε)
  obtain ⟨s, A, hA, hc, hn, hv⟩ := hcover (q^2) (by positivity)
  have hmass : 0 ≤ ∑ i ∈ s, μ.real (A i) := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  obtain ⟨δ, hδ, hδ'⟩ := exists_small_square hmass (half_pos hε)
  refine ⟨s.image A, δ, hδ, fun f hf he hm => ?_⟩
  obtain ⟨hf1, hf2⟩ := hi f hf
  obtain ⟨hg, hgn, hge⟩ := hd f hf
  have hmA : ∀ i ∈ s, MeasurableSet (A i) := fun i his => (hA i his).1
  have hb : (∑ i ∈ s, ∫ x in A i, density f x ∂μ) ≤ N * B := by
    have hsum := sum_integral_le_of_overlap hmA hg hgn hn
    rw [hge] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  have hpoint (i) (his : i ∈ s) : (∫ x in A i, f x ^ 2 ∂μ) ≤
      q^2 * (∫ x in A i, density f x ∂μ) + μ.real (A i) * δ^2 := by
    have hmean := hm (A i) (Finset.mem_image_of_mem A his)
    have hmean2 := pow_le_pow_left₀ (abs_nonneg _) hmean 2
    rw [sq_abs] at hmean2
    have heq := errorSq_center_add hf1 hf2 (hA i his).2 0
    simp only [sub_zero] at heq
    have heq' : errorSq μ (A i) f 0 = ∫ x in A i, f x ^ 2 ∂μ := by
      simp only [errorSq, sub_zero]
    rw [← heq', ← heq]
    exact add_le_add (hv i his f hf) (mul_le_mul_of_nonneg_left hmean2 measureReal_nonneg)
  refine (integral_le_sum_of_cover hU hmA hf2 (fun _ => sq_nonneg _) hc).trans ?_
  refine (Finset.sum_le_sum hpoint).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hh : q^2 * (∑ i ∈ s, ∫ x in A i, density f x ∂μ) ≤ ε / 2 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hb (sq_nonneg q)).trans hq'
  exact (add_le_add hh hδ').trans_eq (add_halves ε)

end YauGap.Rellich
