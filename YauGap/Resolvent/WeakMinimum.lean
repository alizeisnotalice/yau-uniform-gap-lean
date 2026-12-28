module

public import YauGap.Resolvent.Operator
public import YauGap.RayleighHilbertExistence
public import YauGap.Poincare.Surface

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter MeasureTheory Set

namespace YauGap.Resolvent

variable {n : ℕ} {M : Set (E (n + 2))}

private theorem smoothPair_sub (hM : Hypersurface M) {f g : E (n + 2) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    smoothPair hM (fun x => f x - g x) (hf.sub hg) =
      smoothPair hM f hf - smoothPair hM g hg := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact surfaceL2_sub hM hf.continuous hg.continuous
  · exact surfaceGradientL2_sub hM (hf.of_le (by simp)) (hg.of_le (by simp))

private def pairCenter (hM : Hypersurface M) (q : PairL2 M) : PairL2 M :=
  q - (⟪q.fst, surfaceOneL2 hM⟫_ℝ / (surfaceMeasure M).real univ) •
    smoothPair hM (fun _ => 1) contDiff_const

private theorem continuous_pairCenter (hM : Hypersurface M) :
    Continuous (pairCenter hM) := by
  have hfst : Continuous (fun q : PairL2 M => q.fst) := (fstL M).continuous
  have hm : Continuous (fun q : PairL2 M =>
      ⟪q.fst, surfaceOneL2 hM⟫_ℝ / (surfaceMeasure M).real univ) :=
    (hfst.inner continuous_const).div_const _
  change Continuous ((fun q : PairL2 M => q) -
    (fun q : PairL2 M => ⟪q.fst, surfaceOneL2 hM⟫_ℝ / (surfaceMeasure M).real univ) •
      (fun _ : PairL2 M => smoothPair hM (fun _ => 1) contDiff_const))
  exact continuous_id.sub (hm.smul continuous_const)

set_option maxHeartbeats 750000 in
/-- The homogeneous Rayleigh lower bound extends to every zero-mean vector in the graph closure. -/
theorem graph_rayleigh_lower_bound (hM : Hypersurface M) (p : graphClosure hM)
    (hp : ⟪p.val.fst, surfaceOneL2 hM⟫_ℝ = 0) :
    firstRayleighValue M * ‖p.val.fst‖ ^ 2 ≤ ‖p.val.snd‖ ^ 2 := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  let K : Set (PairL2 M) := {q | firstRayleighValue M * ‖(pairCenter hM q).fst‖ ^ 2 ≤
    ‖(pairCenter hM q).snd‖ ^ 2}
  have hc := continuous_pairCenter hM
  have hfst : Continuous (fun q => (pairCenter hM q).fst) := (fstL M).continuous.comp hc
  have hsnd : Continuous (fun q => (pairCenter hM q).snd) :=
    (WithLp.sndL 2 ℝ (ScalarL2 M) (VectorL2 M)).continuous.comp hc
  have hK : IsClosed K := isClosed_le (continuous_const.mul (hfst.norm.pow 2)) (hsnd.norm.pow 2)
  have hSmooth : (smoothGraph hM : Set (PairL2 M)) ⊆ K := by
    rintro _ ⟨f, hf, rfl⟩
    let c := (∫ x, f x ∂surfaceMeasure M) / (surfaceMeasure M).real univ
    let g (x : E (n + 2)) := f x - c
    have hg : ContDiff ℝ ∞ g := hf.sub contDiff_const
    have hden : 0 < (surfaceMeasure M).real univ :=
      ENNReal.toReal_pos (surfaceMeasure_pos hM).ne' (measure_ne_top _ _)
    have hmean : (∫ x, g x ∂surfaceMeasure M) = 0 := by
      change (∫ x, f x - c ∂surfaceMeasure M) = 0
      rw [integral_sub (integrable_surface_of_continuous hM hf.continuous) (integrable_const c),
        integral_const, smul_eq_mul]
      dsimp only [c]
      field_simp
      ring
    have hPair : pairCenter hM (smoothPair hM f hf) = smoothPair hM g hg := by
      have hConst : smoothPair hM (fun _ => c) contDiff_const =
          c • smoothPair hM (fun _ => 1) contDiff_const := by
        simpa only [mul_one] using smoothPair_mul hM (f := fun _ => 1) contDiff_const c
      unfold pairCenter
      rw [smoothPair_fst, inner_surfaceL2_one]
      change smoothPair hM f hf - c • smoothPair hM (fun _ => 1) contDiff_const = _
      rw [← hConst]
      exact (smoothPair_sub hM hf (contDiff_const (c := c))).symm
    change firstRayleighValue M * ‖(pairCenter hM (smoothPair hM f hf)).fst‖ ^ 2 ≤ _
    rw [hPair, smoothPair_fst, smoothPair_snd, surfaceL2_norm_sq, surfaceGradientL2_norm_sq]
    exact firstRayleighValue_mul_surfaceMass_le hg hmean
  have hpc : pairCenter hM p.val = p.val := by
    unfold pairCenter
    rw [hp, zero_div, zero_smul, sub_zero]
  have h := closure_minimal hSmooth hK p.property
  change firstRayleighValue M * ‖(pairCenter hM p.val).fst‖ ^ 2 ≤
    ‖(pairCenter hM p.val).snd‖ ^ 2 at h
  rwa [hpc] at h

theorem surfaceGradientL2_one_eq_zero (hM : Hypersurface M) :
    surfaceGradientL2 hM (fun _ => 1) contDiff_const = 0 := by
  apply Lp.ext
  have hzero : surfaceGradient M (fun _ => 1) =ᵐ[surfaceMeasure M] (0 : E (n + 2) → E (n + 2)) := by
    apply Eventually.of_forall
    intro x
    change surfaceGradient M (fun _ => 1) x = (0 : E (n + 2))
    unfold surfaceGradient gradient
    rw [fderiv_const_apply, map_zero, map_zero]
  have hzero' : ((0 : VectorL2 M) : E (n + 2) → E (n + 2)) =ᵐ[surfaceMeasure M]
      (0 : E (n + 2) → E (n + 2)) := Lp.coeFn_zero _ _ _
  exact (surfaceGradientL2_ae hM (fun _ => 1) contDiff_const).trans (hzero.trans hzero'.symm)

theorem IsWeakEigenvector.mean_zero (hM : Hypersurface M) {l : ℝ} {p : graphClosure hM}
    (hp : IsWeakEigenvector hM l p) (hl : 0 < l) :
    ⟪p.val.fst, surfaceOneL2 hM⟫_ℝ = 0 := by
  have hh := hp.test hM (fun _ => 1) contDiff_const
  rw [surfaceGradientL2_one_eq_zero, inner_zero_right] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left hl.ne'

theorem IsWeakEigenvector.firstRayleighValue_le (hM : Hypersurface M) {l : ℝ}
    {p : graphClosure hM} (hp : IsWeakEigenvector hM l p) (hl : 0 < l) :
    firstRayleighValue M ≤ l := by
  have hlower := graph_rayleigh_lower_bound hM p (hp.mean_zero hM hl)
  have henergy := hp.2 p
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at henergy
  change firstRayleighValue M * ‖J hM p‖ ^ 2 ≤ ‖p.val.snd‖ ^ 2 at hlower
  rw [henergy] at hlower
  exact le_of_mul_le_mul_right hlower (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hp.1))

/-- A weak Rayleigh pair in the graph closure satisfies the weak equation against the entire
closed graph. -/
theorem isWeakEigenvector_of_weakRayleighPair (hM : Hypersurface M) {p : graphClosure hM}
    (hp : IsWeakRayleighPair hM p.val.fst p.val.snd) :
    IsWeakEigenvector hM (firstRayleighValue M) p := by
  have hnotzero : J hM p ≠ 0 := by
    intro h
    have hm := hp.mass_one
    change ‖J hM p‖ ^ 2 = 1 at hm
    rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hm
    norm_num at hm
  refine ⟨hnotzero, ?_⟩
  let K : Set (PairL2 M) := {q | ⟪p.val.snd, q.snd⟫_ℝ =
    firstRayleighValue M * ⟪p.val.fst, q.fst⟫_ℝ}
  have hfst : Continuous (fun q : PairL2 M => q.fst) := (fstL M).continuous
  have hsnd : Continuous (fun q : PairL2 M => q.snd) :=
    (WithLp.sndL 2 ℝ (ScalarL2 M) (VectorL2 M)).continuous
  have hK : IsClosed K := isClosed_eq (continuous_const.inner hsnd)
    (continuous_const.mul (continuous_const.inner hfst))
  have hSmooth : (smoothGraph hM : Set (PairL2 M)) ⊆ K := by
    rintro _ ⟨f, hf, rfl⟩
    exact hp.weak_equation f hf
  intro q
  exact closure_minimal hSmooth hK q.property

/-- The Rayleigh infimum is achieved in the closed graph by a normalized weak eigenvector. -/
theorem exists_firstRayleigh_graph_eigenvector (hM : Hypersurface M) (hn : 0 < n) :
    ∃ p : graphClosure hM, IsWeakEigenvector hM (firstRayleighValue M) p ∧ ‖J hM p‖ ^ 2 = 1 := by
  obtain ⟨s, u, v, hu, hv, hw⟩ := exists_weakRayleighPair hM hn
  let p : PairL2 M := WithLp.toLp 2 (u, v)
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (ScalarL2 M) (VectorL2 M)
  have ht : Tendsto (fun j => smoothPair hM (s.toFun j) (s.smooth j)) atTop (𝓝 p) :=
    e.symm.continuous.continuousAt.tendsto.comp (hu.prodMk_nhds hv)
  have hp : p ∈ graphClosure hM :=
    mem_closure_of_tendsto ht (Eventually.of_forall fun j => ⟨s.toFun j, s.smooth j, rfl⟩)
  let q : graphClosure hM := ⟨p, hp⟩
  exact ⟨q, isWeakEigenvector_of_weakRayleighPair hM (p := q) hw, hw.mass_one⟩

/-- Positive weak eigenvalues on the closed graph of smooth tests and gradients. -/
def weakPositiveSpectrum (hM : Hypersurface M) : Set ℝ :=
  {l | 0 < l ∧ ∃ p : graphClosure hM, IsWeakEigenvector hM l p}

/-- The smooth Rayleigh infimum is the least strictly positive weak eigenvalue. -/
theorem isLeast_weakPositiveSpectrum (hM : Hypersurface M) (hn : 0 < n) :
    IsLeast (weakPositiveSpectrum hM) (firstRayleighValue M) := by
  obtain ⟨p, hp, _⟩ := exists_firstRayleigh_graph_eigenvector hM hn
  refine ⟨⟨firstRayleighValue_pos hM hn, p, hp⟩, ?_⟩
  rintro l ⟨hl, q, hq⟩
  exact hq.firstRayleighValue_le hM hl

end YauGap.Resolvent
