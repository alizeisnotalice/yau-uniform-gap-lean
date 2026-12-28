module

public import YauGap.Rotation.Exponential
public import YauGap.Rotation.ExponentialChart

@[expose] public section

open NormedSpace Filter
open scoped Topology

namespace YauGap.Rotation

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- An exponential remainder that retains one factor of the evaluated infinitesimal motion. -/
theorem norm_exp_apply_remainder_le (A : F →L[ℝ] F) (y : F) (hA : ‖A‖ ≤ 1 / 2) :
    ‖exp A y - y - A y‖ ≤ 2 * ‖A‖ * ‖A y‖ := by
  let ev : (F →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F y
  let term (n : ℕ) : F →L[ℝ] F := (((n.factorial : ℝ))⁻¹) • A ^ n
  have hs : Summable term := expSeries_summable' (𝕂 := ℝ) A
  have he : Summable (fun n ↦ ev (term n)) := hs.map ev ev.continuous
  have htail : exp A y - y - A y = ∑' n : ℕ, ev (term (n + 2)) := by
    rw [exp_eq_tsum ℝ]
    change ev (∑' n, term n) - y - A y = _
    rw [ev.map_tsum hs, ← he.sum_add_tsum_nat_add 2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 : ev (term 0) = y := by simp [term, ev]
    have h1 : ev (term 1) = A y := by simp [term, ev]
    rw [h0, h1]
    abel
  have hmaj (n : ℕ) :
      ‖ev (term (n + 2))‖ ≤ (1 / 2 : ℝ) ^ n * (‖A‖ * ‖A y‖) := by
    have hfact : (1 : ℝ) ≤ ((n + 2).factorial : ℝ) := by
      exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos (n + 2))
    have hcoeff : ((n + 2).factorial : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hfact
    have happly : ev (term (n + 2)) = (((n + 2).factorial : ℝ)⁻¹) • (A ^ (n + 1)) (A y) := by
      change (((n + 2).factorial : ℝ)⁻¹) • (A ^ (n + 2)) y = _
      rw [show n + 2 = (n + 1) + 1 from rfl, pow_succ]
      rfl
    calc
      _ = ((n + 2).factorial : ℝ)⁻¹ * ‖(A ^ (n + 1)) (A y)‖ := by
        rw [happly, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ ‖(A ^ (n + 1)) (A y)‖ := mul_le_of_le_one_left (norm_nonneg _) hcoeff
      _ ≤ ‖A ^ (n + 1)‖ * ‖A y‖ := (A ^ (n + 1)).le_opNorm _
      _ ≤ ‖A‖ ^ (n + 1) * ‖A y‖ :=
        mul_le_mul_of_nonneg_right (norm_pow_le' _ (Nat.succ_pos n)) (norm_nonneg _)
      _ ≤ _ := by
        rw [pow_succ, mul_assoc]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hA n) (by positivity)
  have hgeom : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (‖A‖ * ‖A y‖) :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).mul_right _
  have hsNorm : Summable fun n : ℕ ↦ ‖ev (term (n + 2))‖ :=
    hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hmaj
  calc
    ‖exp A y - y - A y‖ ≤ ∑' n : ℕ, ‖ev (term (n + 2))‖ := by
      rw [htail]
      exact norm_tsum_le_tsum_norm hsNorm
    _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (‖A‖ * ‖A y‖) := hsNorm.tsum_le_tsum hmaj hgeom
    _ = _ := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
      ring

/-- In a fixed small neighbourhood of the zero generator, exponentiating neither
creates nor removes fixed vectors. -/
theorem exp_apply_eq_self_iff {A : F →L[ℝ] F} (y : F) (hA : ‖A‖ < 1 / 2) :
    exp A y = y ↔ A y = 0 := by
  constructor
  · intro hy
    have h := norm_exp_apply_remainder_le A y hA.le
    rw [hy, sub_self, zero_sub, norm_neg] at h
    by_contra! hzero
    have hy₀ := norm_pos_iff.mpr hzero
    have hlt : (2 * ‖A‖) * ‖A y‖ < 1 * ‖A y‖ :=
      mul_lt_mul_of_pos_right (by linarith) hy₀
    linarith
  · exact exp_apply_of_apply_eq_zero

/-- The differentiable unitary chart near the identity restricts to each stabilizer. -/
theorem exists_stabilizer_exp_chart_radius (y : F) :
    ∃ ε > 0, ∀ U : F →L[ℝ] F, ‖U - 1‖ < ε →
      U ∈ unitary (F →L[ℝ] F) → U y = y →
      exp (localExpInverse (F →L[ℝ] F) U) = U ∧
        star (localExpInverse (F →L[ℝ] F) U) = -(localExpInverse (F →L[ℝ] F) U) ∧
        localExpInverse (F →L[ℝ] F) U y = 0 := by
  let B := F →L[ℝ] F
  have hL := (contDiffAt_localExpInverse_one (B := B)).continuousAt.tendsto
  rw [localExpInverse_one] at hL
  have hsmall : ∀ᶠ U in 𝓝 (1 : B), ‖localExpInverse B U‖ < 1 / 2 :=
    (hL.eventually (Metric.ball_mem_nhds (0 : B) (by norm_num : (0 : ℝ) < 1 / 2))).mono
      (fun _ h ↦ by simpa only [Metric.mem_ball, dist_zero_right] using h)
  have hevent : ∀ᶠ U in 𝓝 (1 : B), U ∈ unitary B → U y = y →
      exp (localExpInverse B U) = U ∧ star (localExpInverse B U) = -(localExpInverse B U) ∧
        localExpInverse B U y = 0 := by
    filter_upwards [eventually_localExpInverse_right (B := B),
      eventually_localExpInverse_skew_of_unitary (B := B), hsmall] with U he hs hr hu hy
    refine ⟨he, hs hu, (exp_apply_eq_self_iff y hr).mp ?_⟩
    rw [he, hy]
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff_ball.mp hevent
  exact ⟨ε, hε, fun U hU ↦ he U (by simpa only [Metric.mem_ball, dist_eq_norm] using hU)⟩

end

end YauGap.Rotation
