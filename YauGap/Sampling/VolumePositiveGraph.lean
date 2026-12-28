module

public import YauGap.Sampling.VolumeTraceEnergy
public import YauGap.Sampling.VolumeMinimalChord
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace YauGap.Sampling

open Filter Function MeasureTheory YauGap.Resolvent
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

variable {n : ℕ} {M : Set (E (n + 2))}

/-- A smooth contraction approaching positive part uniformly on the
whole real line. -/
noncomputable def volumePositivePartSmooth (ε s : ℝ) : ℝ :=
  (s + Real.sqrt (s ^ 2 + ε ^ 2)) / 2

theorem contDiff_volumePositivePartSmooth {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (volumePositivePartSmooth ε) := by
  have h_smooth : ContDiff ℝ ∞ (fun s : ℝ => Real.sqrt (s ^ 2 + ε ^ 2)) :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt (fun s => by positivity)
  exact (contDiff_id.add h_smooth).div_const _

theorem abs_volumePositivePartSmooth_sub_le {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    |volumePositivePartSmooth ε s - max s 0| ≤ ε := by
  let w := Real.sqrt (s ^ 2 + ε ^ 2)
  have hl : |s| ≤ w := Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg ε])
  have hu : w ≤ |s| + ε := (Real.sqrt_le_left (by positivity)).2 (by
    nlinarith [sq_abs s, mul_nonneg (abs_nonneg s) hε.le])
  have h_max : max s 0 = (s + |s|) / 2 := by
    rcases le_total s 0 with h | h
    · rw [max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_left h, abs_of_nonneg h]; ring
  rw [h_max]
  change |(s + w) / 2 - (s + |s|) / 2| ≤ ε
  have h0 : 0 ≤ (s + w) / 2 - (s + |s|) / 2 := by linarith
  rw [abs_of_nonneg h0]
  linarith

theorem abs_deriv_volumePositivePartSmooth_le {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    |deriv (volumePositivePartSmooth ε) s| ≤ 1 := by
  let w := Real.sqrt (s ^ 2 + ε ^ 2)
  have h_pos : 0 < s ^ 2 + ε ^ 2 := by positivity
  have hw : 0 < w := Real.sqrt_pos.2 h_pos
  have h_inner : HasDerivAt (fun x : ℝ => x ^ 2 + ε ^ 2) (2 * s) s := by
    simpa using ((hasDerivAt_id s).pow 2).add_const (ε ^ 2)
  have h_sqrt := (Real.hasDerivAt_sqrt h_pos.ne').comp s h_inner
  have h_diff : HasDerivAt (volumePositivePartSmooth ε) ((1 + s / w) / 2) s := by
    have h := ((hasDerivAt_id s).add h_sqrt).div_const 2
    convert h using 1
    · rfl
    · change _ = (1 + 1 / (2 * w) * (2 * s)) / 2
      field_simp [hw.ne']
      <;> ring
  rw [h_diff.deriv]
  have h_abs : |s| ≤ w := Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg ε])
  obtain ⟨hlo, hhi⟩ := abs_le.1 h_abs
  have h0 : -1 ≤ s / w := (le_div_iff₀ hw).2 (by linarith)
  have h1 : s / w ≤ 1 := (div_le_iff₀ hw).2 (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The positive part of a graph trace has a graph lift with no larger
surface energy. The graph limit only uses scalar convergence and the
pointwise chain-rule bound on smooth approximants. -/
theorem exists_volumeGraph_posPart (hM : Hypersurface M) (p : graphClosure hM) :
    ∃ q : graphClosure hM, Jambient hM q = (Lp.posPart (Jambient hM p)) ∧
      ‖q.val.snd‖ ^ 2 ≤ ‖p.val.snd‖ ^ 2 := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  obtain ⟨s, hs, hu, hv⟩ := graph_approximation hM p
  let ε (k : ℕ) := 1 / ((k : ℝ) + 1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let f (k : ℕ) := volumePositivePartSmooth (ε k) ∘ s k
  have hf (k : ℕ) : ContDiff ℝ ∞ (f k) :=
    (contDiff_volumePositivePartSmooth (hε k)).comp (hs k)
  let q (k : ℕ) := smoothGraphVector hM (f k) (hf k)
  let u (k : ℕ) := surfaceL2 hM (s k) (hs k).continuous
  let v (k : ℕ) := surfaceGradientL2 hM (s k) ((hs k).of_le (by simp))
  let C : ℝ := (measureUnivNNReal (surfaceMeasure M) : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹
  have h_grad (k : ℕ) : ‖(q k).val.snd‖ ≤ ‖v k‖ := by
    change ‖surfaceGradientL2 hM (f k) ((hf k).of_le (by simp))‖ ≤ ‖v k‖
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [surfaceGradientL2_ae hM (f k) ((hf k).of_le (by simp)),
      surfaceGradientL2_ae hM (s k) ((hs k).of_le (by simp))] with x hfx hsx
    rw [hfx, hsx]
    change ‖surfaceGradient M (volumePositivePartSmooth (ε k) ∘ s k) x‖ ≤ _
    rw [surfaceGradient_volume_comp_scalar _ _ _
      ((contDiff_volumePositivePartSmooth (hε k)).differentiable (by simp) _)
      ((hs k).differentiable (by simp) _), norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_deriv_volumePositivePartSmooth_le (hε k) (s k x))
  have h_bound (k : ℕ) : ‖Jambient hM (q k) - (Lp.posPart (u k))‖ ≤ C * ε k := by
    apply Lp.norm_le_of_ae_bound (hε k).le
    change ∀ᵐ x ∂surfaceMeasure M, ‖(Jambient hM (q k) - (Lp.posPart (u k))) x‖ ≤ ε k
    filter_upwards [surfaceL2_ae hM (f k) (hf k).continuous, surfaceL2_ae hM (s k) (hs k).continuous,
      Lp.coeFn_posPart (u k), Lp.coeFn_sub (Jambient hM (q k)) (Lp.posPart (u k))] with x hfx hsx hp hx
    rw [hx, Pi.sub_apply, hp]
    change ‖surfaceL2 hM (f k) (hf k).continuous x - max (surfaceL2 hM (s k) (hs k).continuous x) 0‖ ≤ ε k
    rw [hfx, hsx, Real.norm_eq_abs]
    exact abs_volumePositivePartSmooth_sub_le (hε k) (s k x)
  have h_err : Tendsto (fun k => Jambient hM (q k) - (Lp.posPart (u k))) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun k => C * ε k) atTop (𝓝 0) by simpa only [mul_zero] using hεlim.const_mul C)
      (fun _ => norm_nonneg _) h_bound
  have h_pos : Tendsto (fun k => (Lp.posPart (u k))) atTop (𝓝 ((Lp.posPart (Jambient hM p)))) :=
    Lp.continuous_posPart.continuousAt.tendsto.comp hu
  have h_lim : Tendsto (fun k => Jambient hM (q k)) atTop (𝓝 ((Lp.posPart (Jambient hM p)))) := by
    simpa only [sub_add_cancel, zero_add] using h_err.add h_pos
  exact exists_surfaceGraph_of_tendsto_with_energy_bound hM q (Lp.posPart (Jambient hM p))
    (fun k => ‖v k‖ ^ 2) (‖p.val.snd‖ ^ 2) h_lim (hv.norm.pow 2)
    (Eventually.of_forall (fun k => pow_le_pow_left₀ (norm_nonneg _) (h_grad k) 2))

/-- The intrinsic variational resolvent preserves nonnegative scalar
data at every positive scale. -/
theorem volumeVariationalResolvent_nonneg (hM : Hypersurface M) (t : ℝ) (ht : 0 < t)
    (u : ScalarL2 M) (h_u : ∀ᵐ x ∂surfaceMeasure M, 0 ≤ u x) (p : graphClosure hM)
    (h_test : ∀ q : graphClosure hM, ⟪Jambient hM p, Jambient hM q⟫_ℝ +
      t * ⟪p.val.snd, q.val.snd⟫_ℝ = ⟪u, Jambient hM q⟫_ℝ) :
    ∀ᵐ x ∂surfaceMeasure M, 0 ≤ (Jambient hM p) x := by
  obtain ⟨q, hq, h_grad⟩ := exists_volumeGraph_posPart hM p
  have h_ae : (Jambient hM q : E (n + 2) → ℝ) =ᵐ[surfaceMeasure M]
      (fun x => max ((Jambient hM p) x) 0) := by
    rw [hq]
    exact Lp.coeFn_posPart (Jambient hM p)
  have h_norm : ‖Jambient hM q‖ ≤ ‖Jambient hM p‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [h_ae] with x hx
    rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have h_pair : ⟪u, Jambient hM p⟫_ℝ ≤ ⟪u, Jambient hM q⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    apply integral_mono_ae (L2.integrable_inner u (Jambient hM p)) (L2.integrable_inner u (Jambient hM q))
    filter_upwards [h_ae, h_u] with x hx hu
    rw [hx]
    simpa only [RCLike.inner_apply', RCLike.conj_to_real, mul_comm] using
      mul_le_mul_of_nonneg_left (le_max_left ((Jambient hM p) x) (0 : ℝ)) hu
  have h_diff : ‖Jambient hM q - Jambient hM p‖ ^ 2 + t * ‖q.val.snd - p.val.snd‖ ^ 2 ≤ 0 := by
    have h_q := h_test q
    have h_p := h_test p
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h_p
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_comm (Jambient hM p) (Jambient hM q),
      real_inner_comm p.val.snd q.val.snd]
    nlinarith only [h_q, h_p, h_pair,
      pow_le_pow_left₀ (norm_nonneg _) h_norm 2, mul_le_mul_of_nonneg_left h_grad ht.le]
  have h_sq : ‖Jambient hM q - Jambient hM p‖ ^ 2 ≤ 0 :=
    (le_add_of_nonneg_right (mul_nonneg ht.le (sq_nonneg _))).trans h_diff
  have h_eq : Jambient hM q = Jambient hM p := by
    apply sub_eq_zero.mp
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (Jambient hM q - Jambient hM p)])
  rw [← h_eq]
  exact h_ae.mono (fun x hx => by rw [hx]; exact le_max_right _ _)

/-- Positivity of the actual compact surface resolvent on full L². -/
theorem volumeRambient_nonneg (hM : Hypersurface M) (u : ScalarL2 M)
    (h_u : ∀ᵐ x ∂surfaceMeasure M, 0 ≤ u x) :
    ∀ᵐ x ∂surfaceMeasure M, 0 ≤ (Rambient hM u) x := by
  let p := (Jambient hM).adjoint u
  apply volumeVariationalResolvent_nonneg hM 1 zero_lt_one u h_u p
  intro q
  rw [one_mul]
  exact (graph_inner hM p q).symm.trans ((Jambient hM).adjoint_inner_left q u)

end YauGap.Sampling
