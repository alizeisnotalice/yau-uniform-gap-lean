module

public import YauGap.Resolvent.Graph
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter MeasureTheory Set

namespace YauGap.Resolvent

variable {n : ℕ} {M : Set (E (n + 2))}

/-- The resolvent of the graph form with the unit mass term, on the closure of smooth scalar
restrictions. -/
def R (hM : Hypersurface M) : scalarClosure hM →L[ℝ] scalarClosure hM :=
  (J hM).comp (J hM).adjoint

theorem isCompactOperator_R (hM : Hypersurface M) : IsCompactOperator (R hM) :=
  (isCompactOperator_J hM).comp_clm (J hM).adjoint

theorem isSelfAdjoint_R (hM : Hypersurface M) : IsSelfAdjoint (R hM) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', R, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

theorem J_adjoint_injective (hM : Hypersurface M) : Function.Injective (J hM).adjoint := by
  have htop : (J hM).range.topologicalClosure = ⊤ := by
    apply top_unique
    intro x _
    exact denseRange_J hM x
  have hker : (J hM).adjoint.ker = ⊥ := by
    rw [← ContinuousLinearMap.orthogonal_range, ← Submodule.orthogonal_closure, htop]
    exact Submodule.top_orthogonal_eq_bot
  exact LinearMap.ker_eq_bot.mp hker

theorem injective_R (hM : Hypersurface M) : Function.Injective (R hM) :=
  (ContinuousLinearMap.self_comp_adjoint_injective_iff (J hM)).mpr (J_adjoint_injective hM)

theorem inner_R (hM : Hypersurface M) (x y : scalarClosure hM) :
    ⟪x, R hM y⟫_ℝ = ⟪(J hM).adjoint x, (J hM).adjoint y⟫_ℝ :=
  ((J hM).adjoint_inner_left ((J hM).adjoint y) x).symm

theorem inner_R_nonneg (hM : Hypersurface M) (x : scalarClosure hM) : 0 ≤ ⟪x, R hM x⟫_ℝ := by
  rw [inner_R, real_inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem inner_R_pos (hM : Hypersurface M) {x : scalarClosure hM} (hx : x ≠ 0) :
    0 < ⟪x, R hM x⟫_ℝ := by
  rw [inner_R, real_inner_self_eq_norm_sq]
  have h : (J hM).adjoint x ≠ 0 := by
    intro hh
    exact hx ((J_adjoint_injective hM) (hh.trans (map_zero _).symm))
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)

theorem R_norm_apply_le (hM : Hypersurface M) (x : scalarClosure hM) : ‖R hM x‖ ≤ ‖x‖ := by
  have hJa : ‖(J hM).adjoint‖ ≤ 1 := by
    simpa only [LinearIsometryEquiv.norm_map] using J_norm_le_one hM
  calc
    ‖R hM x‖ ≤ ‖(J hM).adjoint x‖ := J_norm_apply_le hM _
    _ ≤ ‖(J hM).adjoint‖ * ‖x‖ := (J hM).adjoint.le_opNorm x
    _ ≤ ‖x‖ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hJa (norm_nonneg x)

theorem R_norm_le_one (hM : Hypersurface M) : ‖R hM‖ ≤ 1 :=
  (R hM).opNorm_le_bound zero_le_one (fun x => by simpa only [one_mul] using R_norm_apply_le hM x)

theorem graph_inner (hM : Hypersurface M) (p q : graphClosure hM) :
    ⟪p, q⟫_ℝ = ⟪J hM p, J hM q⟫_ℝ + ⟪p.val.snd, q.val.snd⟫_ℝ :=
  rfl

/-- The adjoint solves the graph-form equation with a unit mass term. -/
theorem weak_resolvent (hM : Hypersurface M) (x : scalarClosure hM) (q : graphClosure hM) :
    ⟪R hM x, J hM q⟫_ℝ + ⟪((J hM).adjoint x).val.snd, q.val.snd⟫_ℝ = ⟪x, J hM q⟫_ℝ :=
  (graph_inner hM ((J hM).adjoint x) q).symm.trans ((J hM).adjoint_inner_left q x)

/-- A graph vector satisfying the weak eigenvalue equation for every graph test. -/
def IsWeakEigenvector (hM : Hypersurface M) (l : ℝ) (p : graphClosure hM) : Prop :=
  J hM p ≠ 0 ∧
    ∀ q : graphClosure hM, ⟪p.val.snd, q.val.snd⟫_ℝ = l * ⟪J hM p, J hM q⟫_ℝ

theorem IsWeakEigenvector.nonneg (hM : Hypersurface M) {l : ℝ} {p : graphClosure hM}
    (hp : IsWeakEigenvector hM l p) : 0 ≤ l := by
  have h := hp.2 p
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  apply (mul_nonneg_iff_of_pos_right (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hp.1))).mp
  rw [← h]
  exact sq_nonneg _

theorem IsWeakEigenvector.test (hM : Hypersurface M) {l : ℝ} {p : graphClosure hM}
    (hp : IsWeakEigenvector hM l p) (g : E (n + 2) → ℝ) (hg : ContDiff ℝ ∞ g) :
    ⟪p.val.snd, surfaceGradientL2 hM g (hg.of_le (by simp))⟫_ℝ =
      l * ⟪Jambient hM p, surfaceL2 hM g hg.continuous⟫_ℝ :=
  hp.2 (smoothGraphVector hM g hg)

theorem eigenvalue_R_pos (hM : Hypersurface M) {ρ : ℝ} {x : scalarClosure hM}
    (hx : x ≠ 0) (hρ : R hM x = ρ • x) : 0 < ρ := by
  have h := inner_R_pos hM hx
  rw [hρ, real_inner_smul_right x x ρ, real_inner_self_eq_norm_sq] at h
  exact (mul_pos_iff_of_pos_right (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))).mp h

theorem eigenvalue_R_le_one (hM : Hypersurface M) {ρ : ℝ} {x : scalarClosure hM}
    (hx : x ≠ 0) (hρ : R hM x = ρ • x) : ρ ≤ 1 := by
  have h := R_norm_apply_le hM x
  rw [hρ, norm_smul, Real.norm_eq_abs, abs_of_pos (eigenvalue_R_pos hM hx hρ)] at h
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using h) (norm_pos_iff.mpr hx)

/-- An eigenvector of the resolvent lift gives a graph weak eigenvector, with eigenvalue
`ρ⁻¹ - 1` for the Dirichlet form. -/
theorem exists_weakEigenvector_of_R (hM : Hypersurface M) {ρ : ℝ} {x : scalarClosure hM}
    (hx : x ≠ 0) (hρ : R hM x = ρ • x) :
    ∃ p : graphClosure hM, J hM p = x ∧ IsWeakEigenvector hM (ρ⁻¹ - 1) p := by
  have hρpos := eigenvalue_R_pos hM hx hρ
  let p := ρ⁻¹ • (J hM).adjoint x
  have hp : J hM p = x := by
    change J hM (ρ⁻¹ • (J hM).adjoint x) = x
    rw [map_smul]
    change ρ⁻¹ • R hM x = x
    rw [hρ, smul_smul, inv_mul_cancel₀ hρpos.ne', one_smul]
  have hp0 : J hM p ≠ 0 := fun h => hx (hp.symm.trans h)
  refine ⟨p, hp, hp0, ?_⟩
  intro q
  have hh := weak_resolvent hM x q
  rw [hρ, real_inner_smul_left x (J hM q) ρ] at hh
  change ⟪ρ⁻¹ • ((J hM).adjoint x).val.snd, q.val.snd⟫_ℝ = _
  rw [real_inner_smul_left, hp]
  have hz : ⟪((J hM).adjoint x).val.snd, q.val.snd⟫_ℝ =
      ⟪x, J hM q⟫_ℝ - ρ * ⟪x, J hM q⟫_ℝ := by linarith only [hh]
  rw [hz]
  field_simp [hρpos.ne']

/-- Conversely a graph weak eigenvector yields a resolvent eigenvector at the shifted inverse. -/
theorem R_eigenvector_of_weak (hM : Hypersurface M) {l : ℝ} {p : graphClosure hM}
    (hp : IsWeakEigenvector hM l p) :
    R hM (J hM p) = (1 + l)⁻¹ • J hM p := by
  have hl : 0 < 1 + l := by linarith [hp.nonneg hM]
  have hh : p = (1 + l) • (J hM).adjoint (J hM p) := by
    apply ext_inner_right ℝ
    intro q
    calc
      ⟪p, q⟫_ℝ = ⟪J hM p, J hM q⟫_ℝ + l * ⟪J hM p, J hM q⟫_ℝ := by
        rw [graph_inner, hp.2 q]
      _ = (1 + l) * ⟪J hM p, J hM q⟫_ℝ := by ring
      _ = _ := by
        rw [real_inner_smul_left ((J hM).adjoint (J hM p)) q, ContinuousLinearMap.adjoint_inner_left]
  have hJ := congrArg (J hM) hh
  rw [map_smul] at hJ
  change J hM p = (1 + l) • R hM (J hM p) at hJ
  calc
    _ = (1 + l)⁻¹ • ((1 + l) • R hM (J hM p)) := by
      rw [smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    _ = _ := congrArg (fun w : scalarClosure hM => (1 + l)⁻¹ • w) hJ.symm

end YauGap.Resolvent
