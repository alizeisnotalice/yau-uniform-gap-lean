module

public import YauGap.Sampling.VolumeFiniteCutoffs

@[expose] public section

namespace YauGap.Sampling

open Filter Function Metric Set
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The two local smooth extensions of a collar function can be
extended to global smooth branches on a smaller compact chart region.
Using one cutoff preserves their exact common trace. -/
theorem exists_global_collar_branch_extensions
    (a b : E × ℝ → ℝ) {U K : Set (E × ℝ)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (h_trace : ∀ u : E, (u, 0) ∈ U → a (u, 0) = b (u, 0)) :
    ∃ a' b' : E × ℝ → ℝ, ContDiff ℝ ∞ a' ∧ ContDiff ℝ ∞ b' ∧
      EqOn a' a K ∧ EqOn b' b K ∧ ∀ u : E, a' (u, 0) = b' (u, 0) := by
  obtain ⟨V, hV, hKV, hVU⟩ := normal_exists_closure_subset hK.isClosed hU hKU
  obtain ⟨χ, hχ, _, h_supp, h_one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hK.isClosed hKV
  have hχ_support : tsupport χ ⊆ U := by
    change closure (support χ) ⊆ U
    rw [h_supp]
    exact hVU
  have h_mul (f : E × ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f U) : ContDiff ℝ ∞ (fun p => χ p * f p) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ tsupport χ
    · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds (hχ_support hp)))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hp] with q hq
      have h_zero : χ q = 0 := notMem_support.1 (fun hq' => hq (subset_closure hq'))
      rw [h_zero, zero_mul]
  refine ⟨fun p => χ p * a p, fun p => χ p * b p, h_mul a ha, h_mul b hb, ?_, ?_, ?_⟩
  · intro p hp
    change χ p * a p = a p
    rw [(h_one p).1 hp, one_mul]
  · intro p hp
    change χ p * b p = b p
    rw [(h_one p).1 hp, one_mul]
  · intro u
    by_cases hu : χ (u, 0) = 0
    · simp [hu]
    · exact congrArg (χ (u, 0) * ·) (h_trace u (hχ_support (subset_closure hu)))


/-- Shrinking the ambient coordinate neighborhood lets two local
branches be replaced by global smooth extensions without changing
either branch anywhere in the smaller coordinate neighborhood. -/
theorem exists_global_branch_extensions_of_local_chart
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a b : E × ℝ → ℝ) (Y : F → E × ℝ) (x : F) {O : Set F} {U : Set (E × ℝ)}
    (hO : IsOpen O) (hU : IsOpen U) (hx : x ∈ O) (hYx : Y x ∈ U)
    (hY : ContinuousOn Y O) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (h_trace : ∀ u : E, (u, 0) ∈ U → a (u, 0) = b (u, 0)) :
    ∃ (O' : Set F) (a' b' : E × ℝ → ℝ),
      IsOpen O' ∧ x ∈ O' ∧ O' ⊆ O ∧ ContDiff ℝ ∞ a' ∧ ContDiff ℝ ∞ b' ∧
      (∀ y ∈ O', a' (Y y) = a (Y y) ∧ b' (Y y) = b (Y y)) ∧
      (∀ u : E, a' (u, 0) = b' (u, 0)) := by
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hYx)
  have hK : closedBall (Y x) (r / 2) ⊆ U :=
    (closedBall_subset_ball (by linarith)).trans hR
  obtain ⟨a', b', ha', hb', h_eq_a, h_eq_b, h_common⟩ :=
    exists_global_collar_branch_extensions a b hU (isCompact_closedBall _ _) hK ha hb h_trace
  let O' := O ∩ Y ⁻¹' ball (Y x) (r / 2)
  refine ⟨O', a', b', hY.isOpen_inter_preimage hO isOpen_ball,
    ⟨hx, mem_ball_self (by positivity)⟩, inter_subset_left, ha', hb', ?_, h_common⟩
  intro y hy
  have hyv : Y y ∈ closedBall (Y x) (r / 2) := ball_subset_closedBall hy.2
  exact ⟨h_eq_a hyv, h_eq_b hyv⟩

end YauGap.Sampling
