module

public import YauGap.Rotation.ExponentialMetric

@[expose] public section

open scoped InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F] [Fintype ι] [DecidableEq ι]

/-- Euclidean coordinates for endomorphisms with the factor `√2` from the rotation metric. -/
def normalizedCoordinates (b : OrthonormalBasis ι ℝ F) :
    EuclideanSpace ℝ (ι × ι) ≃ₗ[ℝ] (F →L[ℝ] F) :=
  (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (ι × ι)) (√2)
    (Real.sqrt_ne_zero'.mpr (by norm_num))).trans
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι × ι ↦ ℝ)).toLinearEquiv.trans
        ((LinearEquiv.curry ℝ ℝ ι ι).trans
          ((Matrix.toLin b.toBasis b.toBasis).trans LinearMap.toContinuousLinearMap)))

omit [CompleteSpace F] in
theorem inner_normalizedCoordinates (b : OrthonormalBasis ι ℝ F)
    (m : EuclideanSpace ℝ (ι × ι)) (i j : ι) :
    ⟪b i, normalizedCoordinates b m (b j)⟫_ℝ = √2 * m (i, j) := by
  let M : Matrix ι ι ℝ := fun i j ↦ √2 * m (i, j)
  have hM : (normalizedCoordinates b m).toLinearMap = Matrix.toLin b.toBasis b.toBasis M := rfl
  rw [← b.repr_apply_apply]
  change b.toBasis.repr ((normalizedCoordinates b m).toLinearMap (b.toBasis j)) i = _
  rw [hM, ← LinearMap.toMatrix_apply, LinearMap.toMatrix_toLin]

/-- The infinitesimal stabilizer of `y` in Euclidean coordinates. -/
def stabilizerCoordinates (b : OrthonormalBasis ι ℝ F) (y : F) :
    Submodule ℝ (EuclideanSpace ℝ (ι × ι)) where
  carrier := {m | star (normalizedCoordinates b m) = -(normalizedCoordinates b m) ∧
    normalizedCoordinates b m y = 0}
  zero_mem' := by simp
  add_mem' := by
    intro m n hm hn
    change star (normalizedCoordinates b m) = -(normalizedCoordinates b m) ∧
      normalizedCoordinates b m y = 0 at hm
    change star (normalizedCoordinates b n) = -(normalizedCoordinates b n) ∧
      normalizedCoordinates b n y = 0 at hn
    simp only [Set.mem_ofPred_eq, map_add]
    refine ⟨by rw [star_add, hm.1, hn.1, neg_add], ?_⟩
    change normalizedCoordinates b m y + normalizedCoordinates b n y = 0
    rw [hm.2, hn.2, add_zero]
  smul_mem' := by
    intro c m hm
    change star (normalizedCoordinates b m) = -(normalizedCoordinates b m) ∧
      normalizedCoordinates b m y = 0 at hm
    change star (normalizedCoordinates b (c • m)) = -(normalizedCoordinates b (c • m)) ∧
      normalizedCoordinates b (c • m) y = 0
    rw [map_smul]
    refine ⟨by rw [star_smul, star_trivial, hm.1, smul_neg], ?_⟩
    change c • normalizedCoordinates b m y = 0
    rw [hm.2, smul_zero]

/-- Turn normalized stabilizer coordinates into the infinitesimal rotation they represent. -/
def stabilizerOperator (b : OrthonormalBasis ι ℝ F) (y : F) :
    stabilizerCoordinates b y →L[ℝ] (F →L[ℝ] F) :=
  (normalizedCoordinates b |>.toLinearMap.comp (stabilizerCoordinates b y).subtype).toContinuousLinearMap

theorem stabilizerOperator_skew (b : OrthonormalBasis ι ℝ F) (y : F)
    (x : stabilizerCoordinates b y) : star (stabilizerOperator b y x) = -(stabilizerOperator b y x) :=
  x.property.1

theorem stabilizerOperator_apply_base (b : OrthonormalBasis ι ℝ F) (y : F)
    (x : stabilizerCoordinates b y) : stabilizerOperator b y x y = 0 :=
  x.property.2

theorem stabilizerOperator_rotationSpeedSq (b : OrthonormalBasis ι ℝ F) (y : F)
    (x : stabilizerCoordinates b y) : rotationSpeedSq (stabilizerOperator b y x) = ‖x‖ ^ 2 := by
  have h : 2 * rotationSpeedSq (stabilizerOperator b y x) = 2 * ‖x‖ ^ 2 := by
    rw [twice_rotationSpeedSq_eq_sum b (stabilizerOperator_skew b y x)]
    change (∑ j, ‖normalizedCoordinates b (x : EuclideanSpace ℝ (ι × ι)) (b j)‖ ^ 2) =
      2 * ‖(x : EuclideanSpace ℝ (ι × ι))‖ ^ 2
    simp_rw [← b.sum_sq_norm_inner_right (normalizedCoordinates b _ (b _)),
      inner_normalizedCoordinates, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Finset.mul_sum]
    rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  linarith

theorem norm_stabilizerOperator_le (b : OrthonormalBasis ι ℝ F) (y : F)
    (x : stabilizerCoordinates b y) :
    ‖stabilizerOperator b y x‖ ≤ ‖x‖ := by
  have h := opNorm_le_rotationSpeed (stabilizerOperator_skew b y x)
  rwa [stabilizerOperator_rotationSpeedSq, Real.sqrt_sq (norm_nonneg _)] at h

theorem exists_stabilizerOperator_eq (b : OrthonormalBasis ι ℝ F) (y : F)
    {A : F →L[ℝ] F} (hs : star A = -A) (hy : A y = 0) :
    ∃ x : stabilizerCoordinates b y, stabilizerOperator b y x = A := by
  let m := (normalizedCoordinates b).symm A
  have h : normalizedCoordinates b m = A := LinearEquiv.apply_symm_apply _ _
  have hm : m ∈ stabilizerCoordinates b y := by
    change star (normalizedCoordinates b m) = -(normalizedCoordinates b m) ∧
      normalizedCoordinates b m y = 0
    exact ⟨by rw [h, hs], by rw [h, hy]⟩
  exact ⟨⟨m, hm⟩, h⟩

end

end YauGap.Rotation
