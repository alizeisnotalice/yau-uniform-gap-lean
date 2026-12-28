module

public import YauGap.Rotation.ExponentialSmoothDistance
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

open Filter Metric Set
open scoped InnerProductSpace Topology ContDiff

namespace YauGap.Rotation

set_option backward.isDefEq.respectTransparency false

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A (C^2) function with a quadratic central slice and a local minimum on each nearby
parallel slice has a uniform quadratic error on all those slices. -/
theorem uniform_slice_quadratic {q : ℝ × E → ℝ}
    (hq : ContDiffAt ℝ 2 q 0)
    (hLeft : ∀ᶠ x in 𝓝 (0 : E), q (0, x) = ‖x‖ ^ 2)
    (hRight : ∀ᶠ l in 𝓝 (0 : ℝ), q (l, 0) = l ^ 2)
    (hMin : ∀ᶠ p : ℝ × E in 𝓝 0, p.1 ^ 2 ≤ q p) :
    ∃ ε > 0, ∀ (l : ℝ) (x : E), |l| < ε → ‖x‖ < ε →
      l ^ 2 + (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ q (l, x) ∧
        q (l, x) ≤ l ^ 2 + (3 / 2 : ℝ) * ‖x‖ ^ 2 := by
  let d (p : ℝ × E) := q p - ‖p.2‖ ^ 2
  let i : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  let G (p : ℝ × E) := (fderiv ℝ d p).comp i
  let H (p : ℝ × E) := (fderiv ℝ G p).comp i
  have hd : ContDiffAt ℝ 2 d 0 :=
    hq.sub (((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffAt)
  have hG : ContDiffAt ℝ 1 G 0 :=
    (hd.fderiv_right (by decide : (1 : ℕ∞ω) + 1 ≤ 2)).clm_comp contDiffAt_const
  have hH : ContinuousAt H 0 :=
    ((hG.fderiv_right (by decide : (0 : ℕ∞ω) + 1 ≤ 1)).clm_comp
      (contDiffAt_const (c := i))).continuousAt
  have hDerivD (l : ℝ) (x : E) (hx : DifferentiableAt ℝ d (l, x)) :
      HasFDerivAt (fun y ↦ d (l, y)) (G (l, x)) x :=
    hx.hasFDerivAt.comp x (hasFDerivAt_prodMk_right l x)
  have hDerivG (l : ℝ) (x : E) (hx : DifferentiableAt ℝ G (l, x)) :
      HasFDerivAt (fun y ↦ G (l, y)) (H (l, x)) x :=
    hx.hasFDerivAt.comp x (hasFDerivAt_prodMk_right l x)
  have hL₀ : (fun x : E ↦ d (0, x)) =ᶠ[𝓝 0] (fun _ : E ↦ 0) := by
    filter_upwards [hLeft] with x hx
    change q (0, x) - ‖x‖ ^ 2 = 0
    rw [hx, sub_self]
  have hi : Tendsto i (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (i.continuous.continuousAt (x := 0)).tendsto
  have hG₀ : (fun x : E ↦ G (0, x)) =ᶠ[𝓝 0] (fun _ : E ↦ 0) := by
    filter_upwards [hL₀.eventually_nhds, hi.eventually (hd.eventually (by decide))] with x hx hx'
    have hdd : ContDiffAt ℝ 2 d (0, x) := hx'
    have heq := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ)
      (show (fun y : E ↦ d (0, y)) =ᶠ[𝓝 x] (fun _ : E ↦ 0) from hx)
    rw [(hDerivD 0 x (hdd.differentiableAt (by decide))).fderiv] at heq
    exact heq.trans (hasFDerivAt_const (x := x) (c := (0 : ℝ))).fderiv
  have hH₀ : H 0 = 0 := by
    have heq := hG₀.fderiv_eq (𝕜 := ℝ)
    rw [(hDerivG 0 0 (hG.differentiableAt (by decide))).fderiv] at heq
    exact heq.trans (hasFDerivAt_const (x := (0 : E)) (c := (0 : E →L[ℝ] ℝ))).fderiv
  have hHsmall : ∀ᶠ p in 𝓝 (0 : ℝ × E), ‖H p‖ ≤ 1 / 2 := by
    have hb : ∀ᶠ B : E →L[ℝ] E →L[ℝ] ℝ in 𝓝 (H 0), B ∈ ball (H 0) (1 / 2) :=
      ball_mem_nhds (H 0) (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [hH.tendsto.eventually hb] with p hp
    have hp' : dist (H p) 0 < 1 / 2 := by simpa only [hH₀, mem_ball] using hp
    have hd₀ : dist (H p) (0 : E →L[ℝ] (E →L[ℝ] ℝ)) = ‖H p‖ :=
      @dist_zero_right (E →L[ℝ] (E →L[ℝ] ℝ)) (inferInstanceAs (SeminormedAddGroup _)) (H p)
    exact (hd₀ ▸ hp').le
  have hRight' : ∀ᶠ p : ℝ × E in 𝓝 0, q (p.1, 0) = p.1 ^ 2 :=
    (continuous_fst.continuousAt (x := (0 : ℝ × E))).tendsto.eventually hRight
  have hAll : ∀ᶠ p : ℝ × E in 𝓝 0,
      ContDiffAt ℝ 2 q p ∧ ContDiffAt ℝ 2 d p ∧ ContDiffAt ℝ 1 G p ∧
      ‖H p‖ ≤ 1 / 2 ∧ q (p.1, 0) = p.1 ^ 2 ∧ p.1 ^ 2 ≤ q p := by
    filter_upwards [hq.eventually (by decide), hd.eventually (by decide), hG.eventually (by decide),
      hHsmall, hRight', hMin] with p h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  obtain ⟨ρ, hρ, hB⟩ := Metric.eventually_nhds_iff_ball.mp hAll
  refine ⟨ρ, hρ, fun l x hl hx ↦ ?_⟩
  have data (a : E) (ha : ‖a‖ < ρ) :
      ContDiffAt ℝ 2 q (l, a) ∧ ContDiffAt ℝ 2 d (l, a) ∧ ContDiffAt ℝ 1 G (l, a) ∧
      ‖H (l, a)‖ ≤ 1 / 2 ∧ q (l, 0) = l ^ 2 ∧ l ^ 2 ≤ q (l, a) := by
    have hb : (l, a) ∈ ball (0 : ℝ × E) ρ := by
      rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
      exact ⟨hl, ha⟩
    exact hB (l, a) hb
  have hdata0 := data 0 (by simpa only [norm_zero] using hρ)
  have hqMin : IsLocalMin (fun a : E ↦ q (l, a)) 0 := by
    change ∀ᶠ a in 𝓝 (0 : E), q (l, 0) ≤ q (l, a)
    filter_upwards [ball_mem_nhds (0 : E) hρ] with a ha
    have hna : ‖a‖ < ρ := by simpa only [mem_ball, dist_zero_right] using ha
    exact hdata0.2.2.2.2.1.le.trans (data a hna).2.2.2.2.2
  have hDq : HasFDerivAt (fun a : E ↦ q (l, a)) (0 : E →L[ℝ] ℝ) 0 := by
    have hf : HasFDerivAt (fun a : E ↦ q (l, a)) ((fderiv ℝ q (l, 0)).comp i) 0 :=
      (hdata0.1.differentiableAt (by decide)).hasFDerivAt.comp 0
        (hasFDerivAt_prodMk_right l (0 : E))
    have hh := hqMin.hasFDerivAt_eq_zero hf
    rw [hh] at hf
    exact hf
  have hDN : HasFDerivAt (fun a : E ↦ ‖a‖ ^ 2) (0 : E →L[ℝ] ℝ) 0 := by
    simpa using (hasStrictFDerivAt_norm_sq (0 : E)).hasFDerivAt
  have hGzero : G (l, 0) = 0 := by
    have hd₀ : HasFDerivAt (fun a : E ↦ d (l, a)) (0 : E →L[ℝ] ℝ) 0 := by
      have he : ((fun a : E ↦ q (l, a)) - (fun a : E ↦ ‖a‖ ^ 2)) =
          (fun a : E ↦ d (l, a)) := by
        funext a
        simp only [d, Pi.sub_apply]
      rw [← he]
      simpa only [sub_zero] using hDq.sub hDN
    exact (hDerivD l 0 (hdata0.2.1.differentiableAt (by decide))).unique hd₀
  let S := closedBall (0 : E) ‖x‖
  have hS0 : (0 : E) ∈ S := mem_closedBall_self (norm_nonneg _)
  have hSx : x ∈ S := by simp [S]
  have hSρ (a : E) (ha : a ∈ S) : ‖a‖ < ρ :=
    (show ‖a‖ ≤ ‖x‖ by simpa only [S, mem_closedBall, dist_zero_right] using ha).trans_lt
      hx
  have hGbound (a : E) (ha : a ∈ S) : ‖G (l, a)‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
    have h := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun v ↦ G (l, v)) (f' := fun v ↦ H (l, v))
      (fun v hv ↦ (hDerivG l v ((data v (hSρ v hv)).2.2.1.differentiableAt (by decide))).hasFDerivWithinAt)
      (fun v hv ↦ (data v (hSρ v hv)).2.2.2.1) hS0 ha
    simp only [hGzero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (by simpa only [S, mem_closedBall, dist_zero_right] using ha) (by norm_num))
  have hdBound := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun v ↦ d (l, v)) (f' := fun v ↦ G (l, v))
    (fun v hv ↦ (hDerivD l v ((data v (hSρ v hv)).2.1.differentiableAt (by decide))).hasFDerivWithinAt)
    hGbound hS0 hSx
  change ‖(q (l, x) - ‖x‖ ^ 2) - (q (l, 0) - ‖(0 : E)‖ ^ 2)‖ ≤ _ at hdBound
  simp only [hdata0.2.2.2.2.1, norm_zero, zero_pow two_ne_zero, sub_zero, Real.norm_eq_abs]
    at hdBound
  have hLeftBound := (abs_le.mp hdBound).1
  have hRightBound := (abs_le.mp hdBound).2
  constructor <;> nlinarith only [hLeftBound, hRightBound]

variable {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [FiniteDimensional ℝ F] [Fintype ι] [DecidableEq ι]

/-- The squared group distance on the displaced stabilizer has a uniform quadratic bound
with center value (l^2). -/
theorem exists_planeFiber_quadratic_radius (b : OrthonormalBasis ι ℝ F)
    {y w : F} (hy : ‖y‖ = 1) (hw : ‖w‖ = 1) (hyw : ⟪y, w⟫_ℝ = 0) :
    ∃ ε > 0, ∀ (l : ℝ) (x : stabilizerCoordinates b y), |l| < ε → ‖x‖ < ε →
      l ^ 2 + (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ rotationOperatorDistance (planeFiberOperator b y w (l, x)) ^ 2 ∧
        rotationOperatorDistance (planeFiberOperator b y w (l, x)) ^ 2 ≤
          l ^ 2 + (3 / 2 : ℝ) * ‖x‖ ^ 2 := by
  have hwy : ⟪w, y⟫_ℝ = 0 := by rwa [real_inner_comm]
  obtain ⟨η, hη, hQ⟩ := uniform_slice_quadratic (contDiffAt_planeFiberSquaredDistance_zero b y w)
    (eventually_planeFiberSquaredDistance_zero_left b y w)
    (eventually_planeFiberSquaredDistance_zero_right b hy hw hwy)
    (eventually_planeFiberSquaredDistance_ge_squared_angle b hy hw hyw)
  obtain ⟨ρ, hρ, hEq⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_planeFiberSquaredDistance_eq b y w)
  let ε := min η ρ
  refine ⟨ε, lt_min hη hρ, fun l x hl hx ↦ ?_⟩
  have hp : (l, x) ∈ ball (0 : ℝ × stabilizerCoordinates b y) ρ := by
    rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
    exact ⟨hl.trans_le (min_le_right _ _), hx.trans_le (min_le_right _ _)⟩
  rw [hEq (l, x) hp]
  exact hQ l x (hl.trans_le (min_le_left _ _)) (hx.trans_le (min_le_left _ _))

end

end YauGap.Rotation
