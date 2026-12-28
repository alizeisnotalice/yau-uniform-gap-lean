module

public import YauGap.Rotation.ExponentialCoordinates
public import YauGap.Rotation.ScalarKernel
public import Mathlib.Data.Fintype.Prod

@[expose] public section

open InnerProductSpace
open scoped InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F]

/-- The normalized coordinates of a skew operator are skew-symmetric entries. -/
theorem normalizedCoordinates_skew_iff_entries {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ F) (m : EuclideanSpace ℝ (Fin d × Fin d)) :
    star (normalizedCoordinates b m) = -(normalizedCoordinates b m) ↔
      ∀ i j, m (i, j) = -m (j, i) := by
  let A := normalizedCoordinates b m
  have hentry (i j : Fin d) : ⟪b i, A (b j)⟫_ℝ = √2 * m (i, j) :=
    inner_normalizedCoordinates b m i j
  have hunit : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  constructor
  · intro hstar i j
    have h := skew_inner hstar (b j) (b i)
    rw [real_inner_comm (b i) (A (b j)), hentry i j, hentry j i, ← mul_neg] at h
    exact mul_left_cancel₀ hunit h
  · intro hskew
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro j
    apply ext_inner_left_basis b.toBasis
    intro i
    change ⟪b i, A.adjoint (b j)⟫_ℝ = ⟪b i, -(A (b j))⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right, inner_neg_right,
      real_inner_comm (b j) (A (b i)), hentry j i, hentry i j, hskew j i, mul_neg]

/-- In a frame based at its first unit vector, the stabilizer consists of skew coordinate
matrices whose first column vanishes. -/
theorem mem_stabilizerCoordinates_iff_entries {d : ℕ}
    (b : OrthonormalBasis (Fin (d + 1)) ℝ F) (m : EuclideanSpace ℝ (Fin (d + 1) × Fin (d + 1))) :
    m ∈ stabilizerCoordinates b (b 0) ↔
      (∀ i j, m (i, j) = -m (j, i)) ∧ ∀ i, m (i, 0) = 0 := by
  let A := normalizedCoordinates b m
  change (star A = -A ∧ A (b 0) = 0) ↔ _
  refine and_congr (normalizedCoordinates_skew_iff_entries b m) ?_
  have hentry (i : Fin (d + 1)) : ⟪b i, A (b 0)⟫_ℝ = √2 * m (i, 0) :=
    inner_normalizedCoordinates b m i 0
  constructor
  · intro hzero i
    have h := hentry i
    rw [hzero, inner_zero_right] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Real.sqrt_ne_zero'.mpr (by norm_num))
  · intro hzero
    apply ext_inner_left_basis b.toBasis
    intro i
    change ⟪b i, A (b 0)⟫_ℝ = ⟪b i, 0⟫_ℝ
    rw [hentry, hzero, mul_zero, inner_zero_right]

/-- Independent off-diagonal coordinates after deleting the fixed axis. -/
abbrev StrictUpper (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

private def skewEntry {d : ℕ} (f : StrictUpper d → ℝ) (i j : Fin d) : ℝ :=
  if h : i < j then f ⟨(i, j), h⟩ else if h : j < i then -f ⟨(j, i), h⟩ else 0

private theorem skewEntry_skew {d : ℕ} (f : StrictUpper d → ℝ) (i j : Fin d) :
    skewEntry f i j = -skewEntry f j i := by
  rcases lt_trichotomy i j with h | h | h
  · simp [skewEntry, h, not_lt_of_ge h.le]
  · subst j
    simp [skewEntry]
  · simp [skewEntry, h, not_lt_of_ge h.le]

private def fromUpperCoordinates {d : ℕ} (f : StrictUpper d → ℝ) :
    EuclideanSpace ℝ (Fin (d + 1) × Fin (d + 1)) :=
  WithLp.toLp 2 (fun p ↦ Fin.cases 0 (fun i ↦ Fin.cases 0 (skewEntry f i) p.2) p.1)

private theorem fromUpper_zero_col {d : ℕ} (f : StrictUpper d → ℝ) (i : Fin (d + 1)) :
    fromUpperCoordinates f (i, 0) = 0 := by
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [fromUpperCoordinates]

private theorem fromUpper_skew {d : ℕ} (f : StrictUpper d → ℝ) (i j : Fin (d + 1)) :
    fromUpperCoordinates f (i, j) = -fromUpperCoordinates f (j, i) := by
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
    simp [fromUpperCoordinates]
  exact skewEntry_skew f i' j'

private theorem fromUpper_apply {d : ℕ} (f : StrictUpper d → ℝ) (p : StrictUpper d) :
    fromUpperCoordinates f (p.1.1.succ, p.1.2.succ) = f p := by
  change skewEntry f p.1.1 p.1.2 = f p
  simp [skewEntry, p.property]

private def takeUpper {d : ℕ} (b : OrthonormalBasis (Fin (d + 1)) ℝ F) :
    stabilizerCoordinates b (b 0) →ₗ[ℝ] (StrictUpper d → ℝ) where
  toFun m p := m.1 (p.1.1.succ, p.1.2.succ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem takeUpper_injective {d : ℕ} (b : OrthonormalBasis (Fin (d + 1)) ℝ F) :
    Function.Injective (takeUpper b) := by
  intro a c hac
  have ha := (mem_stabilizerCoordinates_iff_entries b a.1).mp a.property
  have hc := (mem_stabilizerCoordinates_iff_entries b c.1).mp c.property
  have hup (i j : Fin d) (h : i < j) : a.1 (i.succ, j.succ) = c.1 (i.succ, j.succ) :=
    congrFun hac ⟨(i, j), h⟩
  apply Subtype.ext
  ext ⟨i, j⟩
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · rw [ha.1 0 j, hc.1 0 j, ha.2 j, hc.2 j]
  · refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rw [ha.2, hc.2]
    · rcases lt_trichotomy i' j' with h | h | h
      · exact hup i' j' h
      · subst j'
        have ha' := ha.1 i'.succ i'.succ
        have hc' := hc.1 i'.succ i'.succ
        change a.1 (i'.succ, i'.succ) = c.1 (i'.succ, i'.succ)
        linarith
      · rw [ha.1 i'.succ j'.succ, hc.1 i'.succ j'.succ, hup j' i' h]

private theorem takeUpper_surjective {d : ℕ} (b : OrthonormalBasis (Fin (d + 1)) ℝ F) :
    Function.Surjective (takeUpper b) := by
  intro f
  have hm : fromUpperCoordinates f ∈ stabilizerCoordinates b (b 0) :=
    (mem_stabilizerCoordinates_iff_entries b _).mpr ⟨fromUpper_skew f, fromUpper_zero_col f⟩
  exact ⟨⟨fromUpperCoordinates f, hm⟩, funext (fromUpper_apply f)⟩

/-- A unit stabilizer in ambient dimension `n + 2` has dimension `n(n+1)/2`. -/
theorem finrank_stabilizerCoordinates_first_axis (n : ℕ)
    (b : OrthonormalBasis (Fin (n + 2)) ℝ F) :
    Module.finrank ℝ (stabilizerCoordinates b (b 0)) = fiberDim n := by
  classical
  let e := LinearEquiv.ofBijective (takeUpper b) ⟨takeUpper_injective b, takeUpper_surjective b⟩
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simpa [fiberDim, StrictUpper, Fintype.card_subtype] using
    (Fintype.card_product_filter_lt (α := Fin (n + 1)))

theorem mem_stabilizerCoordinates_zero_iff_entries {d : ℕ}
    (b : OrthonormalBasis (Fin d) ℝ F) (m : EuclideanSpace ℝ (Fin d × Fin d)) :
    m ∈ stabilizerCoordinates b 0 ↔ ∀ i j, m (i, j) = -m (j, i) := by
  change (star (normalizedCoordinates b m) = -(normalizedCoordinates b m) ∧
    normalizedCoordinates b m 0 = 0) ↔ _
  simpa only [map_zero, eq_self, and_true] using normalizedCoordinates_skew_iff_entries b m

private def takeUpperFull {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ F) :
    stabilizerCoordinates b 0 →ₗ[ℝ] (StrictUpper d → ℝ) where
  toFun m p := m.1 p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem takeUpperFull_injective {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ F) :
    Function.Injective (takeUpperFull b) := by
  intro a c hac
  have ha := (mem_stabilizerCoordinates_zero_iff_entries b a.1).mp a.property
  have hc := (mem_stabilizerCoordinates_zero_iff_entries b c.1).mp c.property
  have hup (i j : Fin d) (h : i < j) : a.1 (i, j) = c.1 (i, j) := congrFun hac ⟨(i, j), h⟩
  apply Subtype.ext
  ext ⟨i, j⟩
  rcases lt_trichotomy i j with h | h | h
  · exact hup i j h
  · subst j
    change a.1 (i, i) = c.1 (i, i)
    linarith only [ha i i, hc i i]
  · rw [ha i j, hc i j, hup j i h]

private theorem takeUpperFull_surjective {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ F) :
    Function.Surjective (takeUpperFull b) := by
  intro f
  let v : EuclideanSpace ℝ (Fin d × Fin d) := WithLp.toLp 2 (fun p ↦ skewEntry f p.1 p.2)
  have hv : v ∈ stabilizerCoordinates b 0 :=
    (mem_stabilizerCoordinates_zero_iff_entries b v).mpr (skewEntry_skew f)
  refine ⟨⟨v, hv⟩, funext fun p ↦ ?_⟩
  change skewEntry f p.1.1 p.1.2 = f p
  simp [skewEntry, p.property]

/-- With no axis fixed, the rotation Lie algebra has dimension `(n+2)(n+1)/2`. -/
theorem finrank_stabilizerCoordinates_zero_axis (n : ℕ) (b : OrthonormalBasis (Fin (n + 2)) ℝ F) :
    Module.finrank ℝ (stabilizerCoordinates b 0) = rotationDim n := by
  classical
  let e := LinearEquiv.ofBijective (takeUpperFull b) ⟨takeUpperFull_injective b, takeUpperFull_surjective b⟩
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simpa [rotationDim, StrictUpper, Fintype.card_subtype] using
    (Fintype.card_product_filter_lt (α := Fin (n + 2)))

end

end YauGap.Rotation
