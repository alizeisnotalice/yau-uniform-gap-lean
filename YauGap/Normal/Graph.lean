module

public import YauGap.Normal.CompactBasis
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! # Unbounded inverse of a compact positive operator on a closed subspace

The kernel on the ambient Hilbert space is the orthogonal complement of
the chosen subspace. We verify maximality by identifying the adjoint graph.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Set

namespace YauGap.Normal.Reciprocal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (V : Submodule ℝ H) [CompleteSpace V] (T : PositiveCompact V)

def pair (x p : H) : Prop :=
  ∃ q : V, q.val = p ∧ T.op q = V.orthogonalProjectionOnto x

omit [CompleteSpace H] in
theorem unique {x p q : H} (hp : pair V T x p) (hq : pair V T x q) : p = q := by
  obtain ⟨u,rfl,hu⟩ := hp
  obtain ⟨v,rfl,hv⟩ := hq
  exact congrArg Subtype.val (T.injective (hu.trans hv.symm))

omit [CompleteSpace H] in
theorem kernel (x : H) : pair V T x 0 ↔ x ∈ Vᗮ := by
  rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff]
  constructor
  · rintro ⟨q,hq,h⟩
    have : q = 0 := Subtype.ext hq
    simpa [this] using h.symm
  · intro h
    exact ⟨0,rfl, (map_zero T.op).trans h.symm⟩

omit [CompleteSpace H] in
theorem nonnegative {x p : H} (hp : pair V T x p) : 0 ≤ ⟪p,x⟫_ℝ := by
  obtain ⟨u,rfl,hu⟩ := hp
  rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, ← hu]
  by_cases hu : u = 0
  · simp [hu]
  exact (T.positive u hu).le

theorem duality (x p : H) :
    pair V T x p ↔ ∀ y q, pair V T y q → ⟪p,y⟫_ℝ = ⟪x,q⟫_ℝ := by
  constructor
  · rintro ⟨u,rfl,hu⟩ y _ ⟨v,rfl,hv⟩
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, ← hv,
      ← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, ← hu]
    exact (T.symmetric u v).symm
  · intro h
    have hp : p ∈ V := by
      rw [← V.orthogonal_orthogonal, Submodule.mem_orthogonal']
      intro y hy
      rw [h y 0 ((kernel V T y).mpr hy), inner_zero_right]
    let u : V := ⟨p,hp⟩
    refine ⟨u,rfl,?_⟩
    apply ext_inner_right ℝ
    intro v
    have hpv : pair V T (T.op v).val v.val :=
      ⟨v,rfl,(V.orthogonalProjectionOnto_mem_subspace_eq_self _).symm⟩
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
    exact (T.symmetric u v).trans (h _ _ hpv)

def domain : Submodule ℝ H :=
  (LinearMap.range T.op.toLinearMap).comap V.orthogonalProjectionOnto.toLinearMap

omit [CompleteSpace H] in
theorem domain_iff (x : H) : x ∈ domain V T ↔ ∃ p, pair V T x p := by
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨q.val,q,rfl,hq⟩
  · rintro ⟨_,q,_,hq⟩
    exact ⟨q,hq⟩

theorem dense_domain : Dense (domain V T : Set H) := by
  have h : (domain V T)ᗮ = ⊥ := by
    apply le_bot_iff.mp
    intro p hp
    have hpair : pair V T 0 p := by
      apply (duality V T 0 p).mpr
      intro y q hq
      rw [inner_zero_left]
      exact Submodule.inner_left_of_mem_orthogonal ((domain_iff V T y).mpr ⟨q,hq⟩) hp
    exact unique V T hpair ((kernel V T 0).mpr (Submodule.zero_mem _))
  have hd : (domain V T).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, h, Submodule.bot_orthogonal_eq_top]
  intro x
  change x ∈ (domain V T).topologicalClosure
  rw [hd]
  exact Submodule.mem_top

def action (x : domain V T) : H := ((domain_iff V T _).mp x.property).choose

theorem action_spec (x : domain V T) : pair V T x.val (action V T x) :=
  ((domain_iff V T _).mp x.property).choose_spec

def operator : H →ₗ.[ℝ] H where
  domain := domain V T
  toFun :=
    { toFun := action V T
      map_add' := by
        intro x y
        apply unique V T (action_spec V T (x+y))
        obtain ⟨u,hu,hu'⟩ := action_spec V T x
        obtain ⟨v,hv,hv'⟩ := action_spec V T y
        exact ⟨u+v,congrArg₂ (· + ·) hu hv, by rw [map_add, hu', hv', Submodule.coe_add, map_add]⟩
      map_smul' := by
        intro c x
        apply unique V T (action_spec V T (c • x))
        obtain ⟨u,hu,hu'⟩ := action_spec V T x
        exact ⟨c • u,congrArg (c • ·) hu, by rw [map_smul, hu', Submodule.coe_smul_of_tower, map_smul]⟩ }

theorem spec (x : (operator V T).domain) : pair V T x.val (operator V T x) := action_spec V T x

theorem selfAdjoint : IsSelfAdjoint (operator V T) := by
  let A := operator V T
  have hD : Dense (A.domain : Set H) := dense_domain V T
  have hform : A.IsFormalAdjoint A := fun x y =>
    (duality V T _ _).mp (spec V T x) _ _ (spec V T y)
  have hdual (x : A.adjoint.domain) : pair V T x.val (A.adjoint x) := by
    apply (duality V T _ _).mpr
    intro y q hq
    let v : A.domain := ⟨y, (domain_iff V T y).mpr ⟨q,hq⟩⟩
    rw [← unique V T (spec V T v) hq]
    exact LinearPMap.adjoint_isFormalAdjoint hD x v
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm _ (LinearPMap.IsFormalAdjoint.le_adjoint hD hform)
  refine ⟨fun x hx => (domain_iff V T x).mpr ⟨_, hdual ⟨x,hx⟩⟩, ?_⟩
  intro x y hxy
  exact unique V T (hdual x) (hxy.symm ▸ spec V T y)

end YauGap.Normal.Reciprocal
