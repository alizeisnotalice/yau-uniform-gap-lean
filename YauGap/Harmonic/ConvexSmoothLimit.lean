module

public import YauGap.Harmonic.ConvexSobolev
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.ContinuousMap.Compact

/-! # Smooth limits on compact convex regions -/

@[expose] public noncomputable section

open scoped BigOperators ContDiff MeasureTheory Topology
open Filter Function MeasureTheory Set TopologicalSpace

namespace YauGap.Harmonic

variable {n : ℕ} {K : Set (E n)}

private theorem norm_iteratedFDeriv_nested {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E n → F) (j k : ℕ) (x : E n) :
    ‖iteratedFDeriv ℝ j (iteratedFDeriv ℝ k f) x‖ = ‖iteratedFDeriv ℝ (k+j) f x‖ := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [← norm_iteratedFDeriv_fderiv, fderiv_iteratedFDeriv,
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_left, ih]
    exact congrArg (fun l => ‖iteratedFDeriv ℝ l f x‖) (by omega)

private theorem convex_jet_cauchy {s : ℕ → E n → ℝ} (hs : ∀ j, ContDiff ℝ ∞ (s j))
    (hK : IsCompact K) (hconv : Convex ℝ K) (hvol : 0 < volume.real K)
    {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D)
    (hCauchy : ∀ k, Tendsto
      (fun z : ℕ × ℕ => ∫ x in K, ‖iteratedFDeriv ℝ k (s z.1) x - iteratedFDeriv ℝ k (s z.2) x‖)
        atTop (𝓝 0)) (k : ℕ) :
    UniformCauchySeqOn (fun j => iteratedFDeriv ℝ k (s j)) atTop K := by
  let I (k : ℕ) (z : ℕ × ℕ) :=
    ∫ x in K, ‖iteratedFDeriv ℝ k (s z.1) x - iteratedFDeriv ℝ k (s z.2) x‖
  let R (z : ℕ × ℕ) := (∑ j ∈ Finset.range (n+2), D^j * I (k+j) z) + D^(n+2) * I (k+n+2) z
  have hR : Tendsto R atTop (𝓝 0) := by
    have hs : Tendsto (fun z => ∑ j ∈ Finset.range (n+2), D^j * I (k+j) z) atTop
        (𝓝 (∑ j ∈ Finset.range (n+2), (0 : ℝ))) :=
      tendsto_finsetSum _ (fun j _ => by simpa only [mul_zero] using (hCauchy (k+j)).const_mul (D^j))
    have ht := hs.add ((hCauchy (k+n+2)).const_mul (D^(n+2)))
    simpa only [Finset.sum_const_zero, zero_add, mul_zero] using ht
  have hbound (z : ℕ × ℕ) (x : E n) (hx : x ∈ K) : volume.real K * ‖iteratedFDeriv ℝ k (s z.1) x - iteratedFDeriv ℝ k (s z.2) x‖ ≤ R z := by
    have h := convex_taylor_average hK hconv hD hdiam
      (((hs z.1).sub (hs z.2)).iteratedFDeriv_right (i := k) (m := ∞) (by simp)) hx
    have hsub (l : ℕ) (y : E n) :
        iteratedFDeriv ℝ l (fun u => s z.1 u - s z.2 u) y =
          iteratedFDeriv ℝ l (s z.1) y - iteratedFDeriv ℝ l (s z.2) y :=
      iteratedFDeriv_sub_apply ((hs z.1).contDiffAt.of_le (by simp)) ((hs z.2).contDiffAt.of_le (by simp))
    simp_rw [norm_iteratedFDeriv_nested] at h
    simp only [hsub] at h
    simpa only [R, I, Nat.add_assoc] using h
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hR.eventually (gt_mem_nhds (mul_pos hvol hε)))
  refine ⟨max N.1 N.2, fun j hj l hl x hx => ?_⟩
  have hsmall := hN (j,l) ⟨(le_max_left _ _).trans hj, (le_max_right _ _).trans hl⟩
  rw [dist_eq_norm]
  exact (lt_of_mul_lt_mul_left ((hbound (j,l) x hx).trans_lt hsmall) hvol.le)

/-- Smooth approximants whose Fréchet derivatives are all L¹ Cauchy have a common smooth
limit on a compact convex set of positive volume. -/
theorem exists_contDiffOn_of_convex_jet_cauchy {s : ℕ → E n → ℝ} (hs : ∀ j, ContDiff ℝ ∞ (s j))
    (hK : IsCompact K) (hconv : Convex ℝ K) (hvol : 0 < volume.real K)
    (hinter : (interior K).Nonempty) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D)
    (hCauchy : ∀ k, Tendsto
      (fun z : ℕ × ℕ => ∫ x in K, ‖iteratedFDeriv ℝ k (s z.1) x - iteratedFDeriv ℝ k (s z.2) x‖)
        atTop (𝓝 0)) :
    ∃ f, ContDiffOn ℝ ∞ f K ∧ TendstoUniformlyOn s f atTop K := by
  classical
  have hS (k : ℕ) := convex_jet_cauchy hs hK hconv hvol hD hdiam hCauchy k
  have hp (k : ℕ) (x : E n) (hx : x ∈ K) :
      ∃ Q, Tendsto (fun j => iteratedFDeriv ℝ k (s j) x) atTop (𝓝 Q) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp (hS k) ε hε
    exact ⟨N, fun j hj l hl => hN j hj l hl x hx⟩
  choose Q hQ using hp
  let P (x : E n) : FormalMultilinearSeries ℝ (E n) ℝ := fun k =>
    if hx : x ∈ K then Q k x hx else 0
  have hP (k : ℕ) :
      TendstoUniformlyOn (fun j => iteratedFDeriv ℝ k (s j)) (fun x => P x k) atTop K :=
    (hS k).tendstoUniformlyOn_of_tendsto (fun x hx => by simpa [P, hx] using hQ k x hx)
  have hc (k : ℕ) : ContinuousOn (fun x => P x k) K :=
    (hP k).continuousOn ((Eventually.of_forall fun j =>
      ((hs j).continuous_iteratedFDeriv (m := k) (by simp)).continuousOn).frequently)
  have hcl : closure (interior K) = K :=
    (hconv.closure_interior_eq_closure_of_nonempty_interior hinter).trans hK.isClosed.closure_eq
  let cur (k : ℕ) := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => E n) ℝ
  have hcu (k : ℕ) : TendstoUniformlyOn (fun j x => (cur k) (iteratedFDeriv ℝ (k+1) (s j) x))
      (fun x => (cur k) (P x (k+1))) atTop K :=
    (cur k).isometry.uniformContinuous.comp_tendstoUniformlyOn (hP (k+1))
  have hAt (k : ℕ) (x : E n) (hx : x ∈ interior K) :
      HasFDerivAt (fun y => P y k) ((cur k) (P x (k+1))) x := by
    refine hasFDerivAt_of_tendstoUniformlyOn isOpen_interior ((hcu k).mono interior_subset) ?_
      (fun y hy => (hP k).tendsto_at (interior_subset hy)) hx
    intro j y _
    have h := ((hs j).differentiable_iteratedFDeriv (by simp :
      (k : WithTop ℕ∞) < ∞) y).hasFDerivAt
    rwa [fderiv_iteratedFDeriv] at h
  let f (x : E n) := (P x 0).curry0
  refine ⟨f, (show HasFTaylorSeriesUpToOn ∞ f P K from ⟨fun _ _ => rfl, ?_, fun k _ => hc k⟩).contDiffOn,
    ?_⟩
  · intro k _ x hx
    change HasFDerivWithinAt (fun y => P y k) ((cur k) (P x (k+1))) K x
    rw [← hcl]
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (hAt k y hy).differentiableAt.differentiableWithinAt) hconv.interior isOpen_interior
    · intro y hy
      rw [hcl] at hy
      exact ((hc k) y hy).mono interior_subset
    · have h := ((cur k).continuous.comp_continuousOn (hc (k+1))) x hx
      exact (h.mono interior_subset).congr' (eventually_mem_nhdsWithin.mono
        (fun y hy => (hAt k y hy).fderiv.symm))
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hP 0) ε hε] with j hj x hx
    have he : (continuousMultilinearCurryFin0 ℝ (E n) ℝ) (iteratedFDeriv ℝ 0 (s j) x) = s j x := by simp
    rw [← he, show f x = (continuousMultilinearCurryFin0 ℝ (E n) ℝ) (P x 0) from rfl,
      (continuousMultilinearCurryFin0 ℝ (E n) ℝ).isometry.dist_eq]
    exact hj x hx

end YauGap.Harmonic
