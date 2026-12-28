module

public import YauGap.Geometry.ReillySphereCollar
public import YauGap.Area.Linearization

@[expose] public section

open scoped ContDiff InnerProductSpace Topology
open Function Set

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

/-- The graph parametrization of an open hemisphere in its tangent hyperplane. -/
def hemisphereGraph {q : LocalAmbient n}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (sphereTangentPlane q))
    (u : LocalModel (n + 1)) : LocalAmbient n :=
  (b.repr.symm u : LocalAmbient n) + Real.sqrt (1 - ‖u‖ ^ 2) • q

theorem hemisphereGraph_zero {q : LocalAmbient n}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (sphereTangentPlane q)) : hemisphereGraph b 0 = q := by
  simp [hemisphereGraph]

theorem orthogonalProjectionOnto_hemisphereGraph {q : LocalAmbient n}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (sphereTangentPlane q)) (u : LocalModel (n + 1)) :
    (sphereTangentPlane q).orthogonalProjectionOnto (hemisphereGraph b u) = b.repr.symm u := by
  have hqT : q ∈ (sphereTangentPlane q)ᗮ :=
    Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span (by simp))
  rw [hemisphereGraph, map_add, map_smul, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hqT, smul_zero, add_zero]

theorem inner_position_hemisphereGraph {q : LocalAmbient n} (hq : ‖q‖ = 1)
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (sphereTangentPlane q)) (u : LocalModel (n + 1)) :
    ⟪q, hemisphereGraph b u⟫_ℝ = Real.sqrt (1 - ‖u‖ ^ 2) := by
  have hOrth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b.repr.symm u).property
  rw [hemisphereGraph, inner_add_right, hOrth, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hq, one_pow, mul_one, zero_add]

theorem norm_hemisphereGraph {q : LocalAmbient n} (hq : ‖q‖ = 1)
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (sphereTangentPlane q))
    {u : LocalModel (n + 1)} (hu : ‖u‖ < 1) : ‖hemisphereGraph b u‖ = 1 := by
  let v := b.repr.symm u
  have hv : ⟪(v : LocalAmbient n), q⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp v.property
  have hu' : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have hsq : ‖hemisphereGraph b u‖ ^ 2 = 1 := by
    change ‖(v : LocalAmbient n) + Real.sqrt (1 - ‖u‖ ^ 2) • q‖ ^ 2 = 1
    rw [norm_add_sq_real, real_inner_smul_right, hv, mul_zero, mul_zero, add_zero, norm_smul,
      hq, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hu']
    change ‖v‖ ^ 2 + (1 - ‖u‖ ^ 2) = 1
    rw [show ‖v‖ = ‖u‖ from b.repr.symm.norm_map u]
    ring
  simpa [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hsq

theorem contDiffAt_hemisphereGraph {q : LocalAmbient n}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (sphereTangentPlane q))
    {u : LocalModel (n + 1)} (hu : ‖u‖ < 1) : ContDiffAt ℝ ∞ (hemisphereGraph b) u := by
  let T := sphereTangentPlane q
  let A : LocalModel (n + 1) →L[ℝ] LocalAmbient n :=
    T.subtypeL.comp b.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hNorm : ContDiffAt ℝ ∞ (fun z : LocalModel (n + 1) => 1 - ‖z‖ ^ 2) u := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact contDiffAt_const.sub (contDiffAt_id.inner ℝ contDiffAt_id)
  have hpos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  exact A.contDiff.contDiffAt.add ((hNorm.sqrt hpos.ne').smul contDiffAt_const)

theorem fderiv_hemisphereGraph_injective {q : LocalAmbient n}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (sphereTangentPlane q))
    {u : LocalModel (n + 1)} (hu : ‖u‖ < 1) : Injective (fderiv ℝ (hemisphereGraph b) u) := by
  let P := (sphereTangentPlane q).orthogonalProjectionOnto
  let B := b.repr.symm.toContinuousLinearEquiv
  have he : P ∘ hemisphereGraph b = B := funext (orthogonalProjectionOnto_hemisphereGraph b)
  have hD := P.comp_hasFDerivAt ((contDiffAt_hemisphereGraph b hu).differentiableAt (by simp)).hasFDerivAt
  rw [he] at hD
  have hEq : P.comp (fderiv ℝ (hemisphereGraph b) u) = B.toContinuousLinearMap :=
    hD.unique B.hasFDerivAt
  intro v w hvw
  apply B.injective
  change B.toContinuousLinearMap v = B.toContinuousLinearMap w
  rw [← hEq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hvw]

/-- The closed sphere is covered by its regular open hemisphere graphs. -/
theorem regular_hemisphereGraph {q : LocalAmbient n}
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (sphereTangentPlane q)) :
    Area.Regular (Metric.ball 0 1) (hemisphereGraph b) := by
  refine ⟨Metric.isOpen_ball, ?_, ?_, ?_⟩
  · intro u hu
    exact (contDiffAt_hemisphereGraph b (by simpa [Metric.mem_ball, dist_zero_right] using hu)).contDiffWithinAt
  · intro u hu
    exact fderiv_hemisphereGraph_injective b (by simpa [Metric.mem_ball, dist_zero_right] using hu)
  · intro u _ v _ huv
    apply b.repr.symm.injective
    simpa only [orthogonalProjectionOnto_hemisphereGraph] using
      congrArg (sphereTangentPlane q).orthogonalProjectionOnto huv

theorem image_hemisphereGraph {q : LocalAmbient n} (hq : ‖q‖ = 1)
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (sphereTangentPlane q)) :
    hemisphereGraph b '' Metric.ball 0 1 = {y | ‖y‖ = 1 ∧ 0 < ⟪q, y⟫_ℝ} := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
    refine ⟨norm_hemisphereGraph hq b hu', ?_⟩
    rw [inner_position_hemisphereGraph hq b u]
    exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg u])
  · rintro ⟨hy, hyp⟩
    let u := b.repr ((sphereTangentPlane q).orthogonalProjectionOnto y)
    have hSq := sphereTangentPlane_projection_norm_sq hq y
    have huSq : ‖u‖ ^ 2 = 1 - ⟪q, y⟫_ℝ ^ 2 := by
      rw [hy, one_pow, ← b.repr.norm_map ((sphereTangentPlane q).orthogonalProjectionOnto y)] at hSq
      linarith
    have hu : ‖u‖ < 1 := by nlinarith [sq_pos_of_pos hyp]
    refine ⟨u, by simpa [Metric.mem_ball, dist_zero_right] using hu, ?_⟩
    apply sphereTangentPlane_projection_injective_on_hemisphere hq (norm_hemisphereGraph hq b hu) hy
    · rw [inner_position_hemisphereGraph hq b u]
      exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg u])
    · exact hyp
    · rw [orthogonalProjectionOnto_hemisphereGraph, show b.repr.symm u = _ from b.repr.symm_apply_apply _]

/-- A hemisphere graph admits the orthogonal coordinate projection as an ambient smooth inverse. -/
theorem exists_hemisphereGraph_with_inverse {q : LocalAmbient n} (hq : ‖q‖ = 1) :
    ∃ (X : LocalModel (n + 1) → LocalAmbient n) (Y : LocalAmbient n → LocalModel (n + 1)),
      Area.Regular (Metric.ball 0 1) X ∧ ContDiff ℝ ∞ Y ∧ X 0 = q ∧ Y q = 0 ∧
      (∀ z, Y (X z) = z) ∧
      X '' Metric.ball 0 1 = {y | ‖y‖ = 1 ∧ 0 < ⟪q, y⟫_ℝ} ∧
      ∀ y, ‖y‖ = 1 → 0 < ⟪q, y⟫_ℝ → X (Y y) = y := by
  let T := sphereTangentPlane q
  have : Fact (Module.finrank ℝ (LocalAmbient n) = (n + 1) + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hT : Module.finrank ℝ T = n + 1 := by
    apply Submodule.finrank_orthogonal_span_singleton
    intro h
    simp [h] at hq
  let b := (stdOrthonormalBasis ℝ T).reindex (finCongr hT)
  let Y := b.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp T.orthogonalProjectionOnto
  have hY (z : LocalModel (n + 1)) : Y (hemisphereGraph b z) = z := by
    change b.repr (T.orthogonalProjectionOnto (hemisphereGraph b z)) = z
    rw [orthogonalProjectionOnto_hemisphereGraph, b.repr.apply_symm_apply]
  have hYq : Y q = 0 := by rw [← hemisphereGraph_zero b, hY]
  refine ⟨hemisphereGraph b, Y, regular_hemisphereGraph b, Y.contDiff, hemisphereGraph_zero b,
    hYq, hY, image_hemisphereGraph hq b, ?_⟩
  intro y hy hypos
  have hyimg : y ∈ hemisphereGraph b '' Metric.ball 0 1 := by
    rw [image_hemisphereGraph hq b]
    exact ⟨hy, hypos⟩
  obtain ⟨z, _, rfl⟩ := hyimg
  rw [hY]

/-- Every unit vector lies in an explicitly regular hemisphere chart. -/
theorem exists_hemisphereGraph {q : LocalAmbient n} (hq : ‖q‖ = 1) :
    ∃ X : LocalModel (n + 1) → LocalAmbient n,
      Area.Regular (Metric.ball 0 1) X ∧ X 0 = q ∧
      X '' Metric.ball 0 1 = {y | ‖y‖ = 1 ∧ 0 < ⟪q, y⟫_ℝ} := by
  obtain ⟨X, _, hX, _, hXq, _, _, hImage, _⟩ := exists_hemisphereGraph_with_inverse hq
  exact ⟨X, hX, hXq, hImage⟩

end

end YauGap.Geometry
