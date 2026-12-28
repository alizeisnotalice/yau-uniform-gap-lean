module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

@[expose] public section

open scoped Topology
open Filter Function Set

namespace YauGap.Hodge

noncomputable section

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- The linear span of powers of the elements of a subspace of real functions. -/
def powerSpan (L : Submodule ℝ C(X, ℝ)) : Submodule ℝ C(X, ℝ) :=
  Submodule.span ℝ (range fun z : L × ℕ => (z.1 : C(X, ℝ)) ^ z.2)

private def multiplierAlgebra (M : Submodule ℝ C(X, ℝ)) : Subalgebra ℝ C(X, ℝ) where
  carrier := {a | ∀ b ∈ M, a * b ∈ M}
  mul_mem' := fun ha hb v hv => by rw [mul_assoc]; exact ha _ (hb _ hv)
  one_mem' := fun b hb => by rwa [one_mul]
  add_mem' := fun ha hb v hv => by rw [add_mul]; exact M.add_mem (ha _ hv) (hb _ hv)
  zero_mem' := fun b _ => by rw [zero_mul]; exact M.zero_mem
  algebraMap_mem' := fun r b hb => by
    rw [← Algebra.smul_def]
    exact M.smul_mem _ hb

/-- A closed linear space containing the powers of a point-separating linear
space of functions contains every continuous function. The derivative of
(t ↦ (z + t • u)^(k+1)) supplies mixed products. -/
theorem powerSpan_topologicalClosure_eq_top (L : Submodule ℝ C(X, ℝ))
    (hSep : ∀ x y : X, x ≠ y → ∃ f ∈ L, f x ≠ f y) :
    (powerSpan L).topologicalClosure = ⊤ := by
  let M := (powerSpan L).topologicalClosure
  let A := multiplierAlgebra M
  have hPow (z : C(X, ℝ)) (hz : z ∈ L) (k : ℕ) : z ^ k ∈ M :=
    (powerSpan L).le_topologicalClosure (Submodule.subset_span ⟨(⟨z, hz⟩, k), rfl⟩)
  have hMixed (u z : C(X, ℝ)) (hu : u ∈ L) (hz : z ∈ L) (k : ℕ) : u * z ^ k ∈ M := by
    let p := fun t : ℝ => (z + t • u) ^ (k + 1)
    have hp (t : ℝ) : p t ∈ M := hPow _ (L.add_mem hz (L.smul_mem t hu)) _
    have hAffine : HasDerivAt (fun t : ℝ => z + t • u) u 0 := by
      change HasDerivAt ((fun _ : ℝ => z) + (fun t : ℝ => t • u)) u 0
      simpa only [one_smul, zero_add, id_eq] using
        (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const u)
    have hP : HasDerivAt p (((k + 1 : ℕ) : ℝ) • (u * z ^ k)) 0 := by
      convert hAffine.fun_pow (k + 1) using 1
      apply ContinuousMap.ext
      intro x
      simp
      ring
    have hDer : (((k + 1 : ℕ) : ℝ) • (u * z ^ k)) ∈ M := by
      apply (powerSpan L).isClosed_topologicalClosure.mem_of_tendsto hP.tendsto_slope
      apply Eventually.of_forall
      intro t
      rw [slope_def_module]
      exact M.smul_mem _ (M.sub_mem (hp t) (hp 0))
    have hK : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    simpa only [inv_smul_smul₀ hK] using M.smul_mem (((k + 1 : ℕ) : ℝ)⁻¹) hDer
  have hGen (u : C(X, ℝ)) (hu : u ∈ L) : u ∈ A := by
    let T : C(X, ℝ) →L[ℝ] C(X, ℝ) := (ContinuousLinearMap.mul ℝ (C(X, ℝ))) u
    have hSpan : powerSpan L ≤ M.comap T.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨z, k⟩, rfl⟩
      exact hMixed u z hu z.property k
    have hClosed : IsClosed (T ⁻¹' (M : Set C(X, ℝ))) :=
      (powerSpan L).isClosed_topologicalClosure.preimage T.continuous
    have hAll : (M : Set C(X, ℝ)) ⊆ T ⁻¹' (M : Set C(X, ℝ)) :=
      closure_minimal hSpan hClosed
    exact hAll
  have hA : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨f, hf, hne⟩ := hSep x y hxy
    exact ⟨f, ⟨f, hGen f hf, rfl⟩, hne⟩
  have hOne : (1 : C(X, ℝ)) ∈ M := by
    simpa using hPow 0 L.zero_mem 0
  have hIncl : (A : Set C(X, ℝ)) ⊆ M := fun a ha => by
    have h := ha 1 hOne
    rwa [mul_one] at h
  have hAll : (A.topologicalClosure : Set C(X, ℝ)) ⊆ M :=
    closure_minimal hIncl (powerSpan L).isClosed_topologicalClosure
  rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hA] at hAll
  exact top_unique hAll

end

end YauGap.Hodge
