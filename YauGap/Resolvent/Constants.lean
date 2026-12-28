module

public import YauGap.Resolvent.Spectrum
public import YauGap.Resolvent.WeakMinimum

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter MeasureTheory Set

namespace YauGap.Resolvent

variable {n : ℕ} {M : Set (E (n + 2))}

/-- The pair of the constant-one function and its zero tangential gradient. -/
def graphOne (hM : Hypersurface M) : graphClosure hM :=
  smoothGraphVector hM (fun _ => 1) contDiff_const

/-- The constant-one mode in the closed scalar subspace. -/
def scalarOne (hM : Hypersurface M) : scalarClosure hM :=
  J hM (graphOne hM)

@[simp] theorem graphOne_fst (hM : Hypersurface M) :
    (graphOne hM).val.fst = surfaceOneL2 hM := rfl

private theorem graphOne_snd (hM : Hypersurface M) : (graphOne hM).val.snd = 0 :=
  surfaceGradientL2_one_eq_zero hM

theorem surfaceOneL2_self (hM : Hypersurface M) :
    ⟪surfaceOneL2 hM, surfaceOneL2 hM⟫_ℝ = (surfaceMeasure M).real univ := by
  rw [show surfaceOneL2 hM = surfaceL2 hM (fun _ => 1) continuous_const from rfl,
    inner_surfaceL2, surfaceInner]
  simp only [integral_const, smul_eq_mul, mul_one]

theorem scalarOne_ne_zero (hM : Hypersurface M) : scalarOne hM ≠ 0 := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hp : 0 < (surfaceMeasure M).real univ :=
    ENNReal.toReal_pos (surfaceMeasure_pos hM).ne' (measure_ne_top _ _)
  intro h
  have hh : (scalarOne hM).val = (0 : ScalarL2 M) :=
    congrArg (fun z : scalarClosure hM => z.val) h
  change surfaceOneL2 hM = 0 at hh
  have hi := surfaceOneL2_self hM
  rw [hh, inner_zero_left] at hi
  exact hp.ne' hi.symm

theorem R_scalarOne (hM : Hypersurface M) : R hM (scalarOne hM) = scalarOne hM := by
  have hw : IsWeakEigenvector hM 0 (graphOne hM) := by
    refine ⟨scalarOne_ne_zero hM, ?_⟩
    intro q
    rw [graphOne_snd, inner_zero_left, zero_mul]
  have h := R_eigenvector_of_weak hM hw
  simpa only [scalarOne, add_zero, inv_one, one_smul] using h

set_option maxHeartbeats 700000 in
/-- A graph vector with zero gradient has a constant scalar component. This uses the weak
Rayleigh bound on the closed graph. -/
theorem scalar_const_of_graph_gradient_zero (hM : Hypersurface M) (hn : 0 < n)
    {p : graphClosure hM} (hp : p.val.snd = 0) : ∃ c : ℝ, J hM p = c • scalarOne hM := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  let c := ⟪p.val.fst, surfaceOneL2 hM⟫_ℝ / (surfaceMeasure M).real univ
  let q := p - c • graphOne hM
  have hden : 0 < (surfaceMeasure M).real univ :=
    ENNReal.toReal_pos (surfaceMeasure_pos hM).ne' (measure_ne_top _ _)
  have hqfst : q.val.fst = p.val.fst - c • surfaceOneL2 hM := rfl
  have hqsnd : q.val.snd = 0 := by
    change p.val.snd - c • (graphOne hM).val.snd = 0
    rw [hp, graphOne_snd, smul_zero, sub_zero]
  have hqmean : ⟪q.val.fst, surfaceOneL2 hM⟫_ℝ = 0 := by
    rw [hqfst, inner_sub_left, real_inner_smul_left, surfaceOneL2_self]
    dsimp only [c]
    field_simp
    ring
  have hbound := graph_rayleigh_lower_bound hM q hqmean
  rw [hqsnd, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hbound
  have hzero : q.val.fst = 0 := by
    by_contra! h
    have hp0 := mul_pos (firstRayleighValue_pos hM hn) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h))
    exact hp0.not_ge hbound
  have hJ : J hM q = 0 := Subtype.ext hzero
  refine ⟨c, ?_⟩
  change J hM (p - c • graphOne hM) = 0 at hJ
  rw [map_sub, map_smul, sub_eq_zero] at hJ
  exact hJ

/-- At the eigenvalue one the resolvent eigenspace consists precisely of constants. -/
theorem eigenspace_one_eq_span_scalarOne (hM : Hypersurface M) (hn : 0 < n) :
    eigenspace hM 1 = ℝ ∙ scalarOne hM := by
  apply le_antisymm
  · intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]
      exact Submodule.zero_mem _
    have hRx : R hM x = (1 : ℝ) • x := Module.End.mem_eigenspace_iff.mp hx
    obtain ⟨p, hp, hw⟩ := exists_weakEigenvector_of_R hM hx0 hRx
    have hp0 : IsWeakEigenvector hM 0 p := by simpa only [inv_one, sub_self] using hw
    have h := hp0.2 p
    rw [zero_mul] at h
    obtain ⟨c, hc⟩ := scalar_const_of_graph_gradient_zero hM hn (inner_self_eq_zero.mp h)
    exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm.trans hp⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    apply Module.End.mem_eigenspace_iff.mpr
    rw [one_smul]
    exact R_scalarOne hM

end YauGap.Resolvent
