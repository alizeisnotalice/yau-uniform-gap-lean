module

public import YauGap.Harmonic.NormalDistribution

@[expose] public noncomputable section

open scoped BigOperators ContDiff Distributions MeasureTheory
open Filter MeasureTheory Set TopologicalSpace

namespace YauGap.Harmonic

open Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {U : Opens E} {μ : Measure E} [IsLocallyFiniteMeasure μ]

/-- Apply the directional derivatives of the list in their listed order. -/
def distributionDerivativeWord : List E → ScalarDistribution U →L[ℝ] ScalarDistribution U
  | [] => ContinuousLinearMap.id ℝ _
  | v :: w => (distributionDerivativeWord w).comp (distributionDerivative v)

/-- All tangential derivatives are represented by functions square-integrable in the domain. -/
def TangentialL2 (μ : Measure E) (V : Set E) (T : ScalarDistribution U) : Prop :=
  ∀ l : List E, (∀ v ∈ l, v ∈ V) → DistributionL2 μ (distributionDerivativeWord l T)

variable {V : Set E} {T S : ScalarDistribution U}

theorem tangentialL2_zero : TangentialL2 μ V (0 : ScalarDistribution U) := by
  intro l _
  rw [map_zero]
  exact distributionL2_zero

theorem TangentialL2.add (hT : TangentialL2 μ V T) (hS : TangentialL2 μ V S) :
    TangentialL2 μ V (T + S) := by
  intro l hl
  rw [map_add]
  exact (hT l hl).add (hS l hl)

theorem TangentialL2.derivative (hT : TangentialL2 μ V T) {v : E} (hv : v ∈ V) :
    TangentialL2 μ V (distributionDerivative v T) := by
  intro l hl
  exact hT (v :: l) fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hv) (hl w)

theorem TangentialL2.multiply (hT : TangentialL2 μ V T) (hU : IsCompact (closure (U : Set E)))
    {a : E → ℝ} (ha : ContDiff ℝ ∞ a) : TangentialL2 μ V (distributionMultiply a T) := by
  intro l
  induction l generalizing a T with
  | nil =>
    intro _
    exact (hT [] (by simp)).multiply hU ha
  | cons v l ih =>
    intro hl
    have hv : v ∈ V := hl v (by simp)
    have htail : ∀ w ∈ l, w ∈ V := fun w hw => hl w (List.mem_cons_of_mem v hw)
    change DistributionL2 μ (distributionDerivativeWord l (distributionDerivative v (distributionMultiply a T)))
    rw [distributionDerivative_multiply v ha, map_add]
    exact (ih (hT.derivative hv) ha htail).add
      (ih hT (continuousDiff_directionalDerivative ha v) htail)

/-- Tangential square-integrability through a prescribed number of normal derivatives. -/
def NormalL2 (μ : Measure E) (V : Set E) (ν : E) : ℕ → ScalarDistribution U → Prop
  | 0, T => TangentialL2 μ V T
  | k + 1, T => TangentialL2 μ V T ∧ NormalL2 μ V ν k (distributionDerivative ν T)

variable {ν : E} {k : ℕ}

theorem NormalL2.tangential (hT : NormalL2 μ V ν k T) : TangentialL2 μ V T := by
  cases k with
  | zero => exact hT
  | succ _ => exact hT.1

theorem NormalL2.prev (hT : NormalL2 μ V ν (k + 1) T) : NormalL2 μ V ν k T := by
  induction k generalizing T with
  | zero => exact hT.1
  | succ k ih => exact ⟨hT.1, ih hT.2⟩

theorem normalL2_zero (k : ℕ) : NormalL2 μ V ν k (0 : ScalarDistribution U) := by
  induction k with
  | zero => exact tangentialL2_zero
  | succ k ih =>
    refine ⟨tangentialL2_zero, ?_⟩
    simpa only [map_zero] using ih

theorem NormalL2.add (hT : NormalL2 μ V ν k T) (hS : NormalL2 μ V ν k S) : NormalL2 μ V ν k (T + S) := by
  induction k generalizing T S with
  | zero => exact TangentialL2.add hT hS
  | succ k ih =>
    refine ⟨hT.1.add hS.1, ?_⟩
    rw [map_add]
    exact ih hT.2 hS.2

theorem normalL2_sum {ι : Type*} (s : Finset ι) (f : ι → ScalarDistribution U)
    (h : ∀ j ∈ s, NormalL2 μ V ν k (f j)) : NormalL2 μ V ν k (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using normalL2_zero (μ := μ) (V := V) (ν := ν) (U := U) k
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem NormalL2.derivative (hT : NormalL2 μ V ν k T) {v : E} (hv : v ∈ V) :
    NormalL2 μ V ν k (distributionDerivative v T) := by
  induction k generalizing T with
  | zero => exact TangentialL2.derivative hT hv
  | succ k ih =>
    refine ⟨hT.1.derivative hv, ?_⟩
    rw [distributionDerivative_comm ν v]
    exact ih hT.2

theorem NormalL2.derivativeWord (hT : NormalL2 μ V ν k T) {l : List E} (hl : ∀ v ∈ l, v ∈ V) :
    NormalL2 μ V ν k (distributionDerivativeWord l T) := by
  induction l generalizing T with
  | nil => exact hT
  | cons v l ih =>
    exact ih (hT.derivative (hl v (by simp))) (fun w hw => hl w (List.mem_cons_of_mem v hw))

theorem NormalL2.multiply (hT : NormalL2 μ V ν k T) (hU : IsCompact (closure (U : Set E)))
    {a : E → ℝ} (ha : ContDiff ℝ ∞ a) : NormalL2 μ V ν k (distributionMultiply a T) := by
  induction k generalizing a T with
  | zero => exact TangentialL2.multiply hT hU ha
  | succ k ih =>
    refine ⟨hT.1.multiply hU ha, ?_⟩
    rw [distributionDerivative_multiply ν ha]
    exact (ih hT.2 ha).add (ih hT.prev (continuousDiff_directionalDerivative ha ν))

/-- A normal-form equation with at most one normal derivative on its right-hand side
recovers normal derivatives of every finite order. Coefficients are smooth on a neighborhood
of the closed region, and the hypotheses retain all tangential derivatives of the first jet. -/
theorem normalL2_of_normal_form (hU : IsCompact (closure (U : Set E)))
    (hT : TangentialL2 μ V T) (hνT : TangentialL2 μ V (distributionDerivative ν T))
    {ι : Type*} (s : Finset ι) (a : ι → E → ℝ) (l : ι → List E) (normal : ι → Bool)
    (ha : ∀ j ∈ s, ContDiff ℝ ∞ (a j)) (hl : ∀ j ∈ s, ∀ w ∈ l j, w ∈ V)
    (hPDE : distributionDerivative ν (distributionDerivative ν T) =
      ∑ j ∈ s, distributionMultiply (a j)
        (distributionDerivativeWord (l j) (if normal j then distributionDerivative ν T else T))) :
    ∀ k : ℕ, NormalL2 μ V ν k T := by
  have hAll : ∀ k : ℕ, NormalL2 μ V ν (k + 1) T := by
    intro k
    induction k with
    | zero => exact ⟨hT, hνT⟩
    | succ k ih =>
      refine ⟨hT, hνT, ?_⟩
      rw [hPDE]
      apply normalL2_sum
      intro j hj
      apply NormalL2.multiply _ hU (ha j hj)
      apply NormalL2.derivativeWord _ (hl j hj)
      split
      · exact ih.2
      · exact ih.prev
  exact fun k => (hAll k).prev

end YauGap.Harmonic
