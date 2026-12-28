module

public import YauGap.Sampling.VolumeCollar
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of the fixed bump is bounded on its fixed support. -/
theorem exists_volumeCollarBump_fderiv_bound : ∃ M : ℝ, 0 ≤ M ∧
    ∀ t ∈ Icc (-2 : ℝ) 2, ‖fderiv ℝ volumeCollarBump t‖ ≤ M := by
  have h_bump : ContDiff ℝ 1 volumeCollarBump := volumeCollarBump.contDiff
  have h_cont : Continuous (fun t : ℝ => ‖fderiv ℝ volumeCollarBump t‖) :=
    (h_bump.continuous_fderiv (by norm_num)).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image h_cont.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun t ht => (hM ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩

/-- The derivative of the pulled-back scaled bump costs at most its
fixed derivative bound divided by the collar width. -/
theorem norm_fderiv_volumeCollarBump_scaled_le {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (p : E × ℝ) (hp : |p.2| ≤ 2 * ε)
    (hbound : ∀ t ∈ Icc (-2 : ℝ) 2, ‖fderiv ℝ volumeCollarBump t‖ ≤ M) :
    ‖fderiv ℝ (fun q : E × ℝ => volumeCollarBump (q.2 / ε)) p‖ ≤ M / ε := by
  let P : E × ℝ →L[ℝ] ℝ := ε⁻¹ • ContinuousLinearMap.snd ℝ E ℝ
  have h_P (q : E × ℝ) : P q = q.2 / ε := by
    simp [P, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have h_loc : P p ∈ Icc (-2 : ℝ) 2 := by
    rw [mem_Icc, ← abs_le, h_P, abs_div, abs_of_pos hε, div_le_iff₀ hε]
    exact hp
  have h_normP : ‖P‖ ≤ 1 / ε := by
    rw [show ‖P‖ = ‖ε⁻¹‖ * ‖ContinuousLinearMap.snd ℝ E ℝ‖ from norm_smul _ _,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hε.le)]
    simpa only [one_div, mul_one] using
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_snd_le ℝ E ℝ) (inv_nonneg.2 hε.le)
  have h_bump_cont : ContDiff ℝ 1 volumeCollarBump := volumeCollarBump.contDiff
  have h_bump := h_bump_cont.differentiable (by norm_num) (P p)
  have h_eq : (fun q : E × ℝ => volumeCollarBump (q.2 / ε)) = volumeCollarBump ∘ P := by
    funext q
    change _ = volumeCollarBump (P q)
    rw [h_P]
  rw [h_eq, (h_bump.hasFDerivAt.comp p P.hasFDerivAt).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa only [div_eq_mul_inv, one_mul] using
      mul_le_mul (hbound (P p) h_loc) h_normP (norm_nonneg _) hM)

/-- In the collar, multiplying the scaled-bump derivative by the
normal error cancels the inverse-width factor. -/
theorem norm_fderiv_volumeCollarBlend_le (trace f : E × ℝ → ℝ)
    (htrace : ContDiff ℝ ∞ trace) (hf : ContDiff ℝ ∞ f)
    {ε L M : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (p : E × ℝ) (hp : |p.2| ≤ 2 * ε)
    (htrace_bound : ‖fderiv ℝ trace p‖ ≤ L) (hf_bound : ‖fderiv ℝ f p‖ ≤ L)
    (h_diff : |f p - trace p| ≤ L * |p.2|)
    (h_bump : ∀ t ∈ Icc (-2 : ℝ) 2, ‖fderiv ℝ volumeCollarBump t‖ ≤ M) :
    ‖fderiv ℝ (fun q : E × ℝ => volumeCollarBump (q.2 / ε) * trace q +
      (1 - volumeCollarBump (q.2 / ε)) * f q) p‖ ≤ 3 * L + 2 * L * M := by
  let w (q : E × ℝ) := volumeCollarBump (q.2 / ε)
  have hw : ContDiff ℝ ∞ w := volumeCollarBump.contDiff.comp (contDiff_snd.div_const _)
  have hw0 : 0 ≤ w p := volumeCollarBump.nonneg
  have hw1 : w p ≤ 1 := volumeCollarBump.le_one
  have hwD := norm_fderiv_volumeCollarBump_scaled_le hε hM p hp h_bump
  have h_eq : (fun q : E × ℝ => volumeCollarBump (q.2 / ε) * trace q +
      (1 - volumeCollarBump (q.2 / ε)) * f q) = fun q => trace q + (1 - w q) * (f q - trace q) := by
    funext q
    dsimp only [w]
    ring
  have hdTrace := (htrace.differentiable (by simp) p).hasFDerivAt
  have hdf := (hf.differentiable (by simp) p).hasFDerivAt
  have hdw := (hw.differentiable (by simp) p).hasFDerivAt
  have hd := hdTrace.add ((hdw.const_sub 1).mul (hdf.sub hdTrace))
  have h_L : ‖fderiv ℝ f p - fderiv ℝ trace p‖ ≤ 2 * L := by
    exact (norm_sub_le _ _).trans (by linarith only [htrace_bound, hf_bound])
  have h_first : ‖(1 - w p) • (fderiv ℝ f p - fderiv ℝ trace p)‖ ≤ 2 * L := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hw1)]
    exact (mul_le_mul_of_nonneg_left h_L (sub_nonneg.2 hw1)).trans (by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (sub_le_self 1 hw0) (by positivity : 0 ≤ 2 * L))
  have h_second : ‖(f p - trace p) • -fderiv ℝ w p‖ ≤ 2 * L * M := by
    rw [norm_smul, Real.norm_eq_abs, norm_neg]
    have hW : ‖fderiv ℝ w p‖ ≤ M / ε := hwD
    calc
      _ ≤ (L * (2 * ε)) * (M / ε) :=
        mul_le_mul (h_diff.trans (mul_le_mul_of_nonneg_left hp hL)) hW (norm_nonneg _) (by positivity)
      _ = _ := by field_simp [hε.ne']
  rw [h_eq]
  change ‖fderiv ℝ (trace + (fun q => 1 - w q) * (f - trace)) p‖ ≤ _
  rw [hd.fderiv]
  exact (norm_add_le _ _).trans ((add_le_add htrace_bound ((norm_add_le _ _).trans
    (add_le_add h_first h_second))).trans (by ring_nf; exact le_rfl))

/-- A uniform derivative bound for the actual smooth collar patch. It
uses the same fixed derivative and normal-slope bounds on both sides. -/
theorem norm_fderiv_volumeCollarApprox_le (a b : E × ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) {ε L M : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (p : E × ℝ) (htrace : ‖fderiv ℝ (fun q : E × ℝ => a (q.1, 0)) p‖ ≤ L)
    (ha_bound : ‖fderiv ℝ a p‖ ≤ L) (hb_bound : ‖fderiv ℝ b p‖ ≤ L)
    (ha_diff : |a p - a (p.1, 0)| ≤ L * |p.2|)
    (hb_diff : |b p - a (p.1, 0)| ≤ L * |p.2|)
    (h_bump : ∀ t ∈ Icc (-2 : ℝ) 2, ‖fderiv ℝ volumeCollarBump t‖ ≤ M) :
    ‖fderiv ℝ (volumeCollarApprox a b ε) p‖ ≤ 3 * L + 2 * L * M := by
  let trace (q : E × ℝ) := a (q.1, 0)
  have h_trace_cont : ContDiff ℝ ∞ trace := ha.comp (contDiff_fst.prodMk contDiff_const)
  have h_le : L ≤ 3 * L + 2 * L * M := by nlinarith [mul_nonneg hL hM]
  rcases lt_trichotomy p.2 0 with h_neg | h_zero | h_pos
  · have h_eq : volumeCollarApprox a b ε =ᶠ[𝓝 p] fun q => volumeCollarBump (q.2 / ε) * trace q +
      (1 - volumeCollarBump (q.2 / ε)) * b q := by
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h_neg] with q hq
      simp [volumeCollarApprox, volumePiecewiseTrace, trace, not_le_of_gt hq]
    by_cases hp : |p.2| ≤ 2 * ε
    · rw [h_eq.fderiv_eq]
      exact norm_fderiv_volumeCollarBlend_le trace b h_trace_cont hb hε hL hM p hp
        htrace hb_bound hb_diff h_bump
    · have h_out : volumePiecewiseTrace a b =ᶠ[𝓝 p] b := by
        filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h_neg] with q hq
        simp [volumePiecewiseTrace, not_le_of_gt hq]
      rw [fderiv_volumeCollarApprox_eq_outside a b hε p (lt_of_not_ge hp), h_out.fderiv_eq]
      exact hb_bound.trans h_le
  · have h_open : IsOpen {q : E × ℝ | |q.2 / ε| < 1} :=
      isOpen_lt (continuous_abs.comp (continuous_snd.div_const _)) continuous_const
    have h_mem : p ∈ {q : E × ℝ | |q.2 / ε| < 1} := by simp [h_zero]
    have h_eq : volumeCollarApprox a b ε =ᶠ[𝓝 p] trace := by
      filter_upwards [h_open.mem_nhds h_mem] with q hq
      have h_one : volumeCollarBump (q.2 / ε) = 1 := volumeCollarBump.one_of_mem_closedBall (by
        change dist (q.2 / ε) 0 ≤ 1
        rw [Real.dist_eq, sub_zero]
        exact le_of_lt hq)
      simp [volumeCollarApprox, trace, h_one]
    rw [h_eq.fderiv_eq]
    exact htrace.trans h_le
  · have h_eq : volumeCollarApprox a b ε =ᶠ[𝓝 p] fun q => volumeCollarBump (q.2 / ε) * trace q +
      (1 - volumeCollarBump (q.2 / ε)) * a q := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h_pos] with q hq
      simp [volumeCollarApprox, volumePiecewiseTrace, trace, hq.le]
    by_cases hp : |p.2| ≤ 2 * ε
    · rw [h_eq.fderiv_eq]
      exact norm_fderiv_volumeCollarBlend_le trace a h_trace_cont ha hε hL hM p hp
        htrace ha_bound ha_diff h_bump
    · have h_out : volumePiecewiseTrace a b =ᶠ[𝓝 p] a := by
        filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h_pos] with q hq
        simp [volumePiecewiseTrace, hq.le]
      rw [fderiv_volumeCollarApprox_eq_outside a b hε p (lt_of_not_ge hp), h_out.fderiv_eq]
      exact ha_bound.trans h_le

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The ambient Dirichlet cost converges for the smooth common-trace
collar approximation whenever the reference measure has no mass on
the interface. The pointwise eventual equality of differentials
accounts for the limit away from that interface. -/
theorem tendsto_integral_volumeCollarApprox_energy
    (ν : Measure (E × ℝ)) [IsFiniteMeasure ν] (h_interface : ν {p | p.2 = 0} = 0)
    (a b : E × ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) (hε_lim : Tendsto ε atTop (𝓝 0))
    {L : ℝ} (hL : 0 ≤ L)
    (htrace : ∀ p, ‖fderiv ℝ (fun q : E × ℝ => a (q.1, 0)) p‖ ≤ L)
    (ha_bound : ∀ p, ‖fderiv ℝ a p‖ ≤ L) (hb_bound : ∀ p, ‖fderiv ℝ b p‖ ≤ L)
    (ha_diff : ∀ p, |a p - a (p.1, 0)| ≤ L * |p.2|)
    (hb_diff : ∀ p, |b p - a (p.1, 0)| ≤ L * |p.2|) :
    Tendsto (fun j => ∫ p, ‖fderiv ℝ (volumeCollarApprox a b (ε j)) p‖ ^ 2 ∂ν) atTop
      (𝓝 (∫ p, ‖fderiv ℝ (volumePiecewiseTrace a b) p‖ ^ 2 ∂ν)) := by
  obtain ⟨M, hM, h_bump⟩ := exists_volumeCollarBump_fderiv_bound
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (3 * L + 2 * L * M) ^ 2)
    ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall (fun j =>
      (((contDiff_volumeCollarApprox a b ha hb (hε j)).continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable)
  · exact Eventually.of_forall (fun j => Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_volumeCollarApprox_le a b ha hb
        (hε j) hL hM p (htrace p) (ha_bound p) (hb_bound p) (ha_diff p) (hb_diff p) h_bump) _))
  · have h_nonzero : ∀ᵐ p : E × ℝ ∂ν, p.2 ≠ 0 := ae_iff.2 (by simpa using h_interface)
    filter_upwards [h_nonzero] with p hp
    have hp' : 0 < |p.2| / 2 := by positivity [abs_pos.2 hp]
    have h_small : ∀ᶠ j in atTop, ε j < |p.2| / 2 := hε_lim (gt_mem_nhds hp')
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h_small] with j hj
    rw [fderiv_volumeCollarApprox_eq_outside a b (hε j) p (by linarith)]

end YauGap.Sampling
