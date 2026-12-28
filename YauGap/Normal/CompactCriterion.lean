module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Compactness by an estimate with arbitrarily small remainder -/

@[expose] public noncomputable section

open Set Metric

namespace YauGap.Normal

variable {A B : Type} [PseudoMetricSpace A] [PseudoMetricSpace B]
  {S : Set A} {T : Set B}

/-- Finite approximations in the weaker norm give finite approximations
of the image if the error can be made uniformly small on bounded sets. -/
theorem totallyBounded_transfer (p : S → B) (ht : TotallyBounded T)
    (hp : ∀ x, p x ∈ T)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y, dist (p x) (p y) < δ → dist x.val y.val < ε) :
    TotallyBounded S := by
  classical
  apply Metric.totallyBounded_of_finite_discretization
  intro ε he
  obtain ⟨δ,hd,h⟩ := hu ε he
  obtain ⟨t,ht',hs⟩ := Metric.totallyBounded_iff.mp ht (δ / 2) (by positivity)
  have hdata (x : S) : ∃ z : t, dist (p x) z.val < δ / 2 := by
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hs (hp x))
    obtain ⟨hm,hb⟩ := mem_iUnion.mp hz
    exact ⟨⟨z,hm⟩,hb⟩
  choose r hr using hdata
  refine ⟨t, ht'.fintype, r, fun x y hxy => h x y ?_⟩
  have hx := hr x
  rw [hxy] at hx
  exact (dist_triangle_right _ _ (r y).val).trans_lt
    ((add_lt_add hx (hr y)).trans_eq (add_halves δ))

theorem totallyBounded_estimate (p : S → B) (ht : TotallyBounded T) (hp : ∀ x, p x ∈ T)
    (hu : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ x y,
      dist x.val y.val ^ 2 ≤ C * dist (p x) (p y) ^ 2 + η) :
    TotallyBounded S := by
  apply totallyBounded_transfer p ht hp
  intro ε he
  obtain ⟨C, hC, h⟩ := hu (ε^2/2) (by positivity)
  refine ⟨√(ε^2/2/C), by positivity, fun x y hxy => ?_⟩
  have hh := (Real.lt_sqrt dist_nonneg).mp hxy
  have he' := (lt_div_iff₀' hC).mp hh
  exact lt_of_not_ge fun h' => by
    linarith [h x y, pow_le_pow_left₀ he.le h' 2]

end YauGap.Normal
