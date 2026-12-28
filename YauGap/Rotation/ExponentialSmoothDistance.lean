module

public import YauGap.Rotation.ExponentialOperatorDistance
public import YauGap.Rotation.ExponentialChart
public import YauGap.Rotation.ExponentialCoordinates

@[expose] public section

open NormedSpace Filter
open scoped InnerProductSpace Topology ContDiff

namespace YauGap.Rotation

noncomputable section

variable {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [FiniteDimensional ℝ F] [Fintype ι] [DecidableEq ι]

/-- Squared group distance near the identity agrees on special orthogonal matrices
with the trace-norm square of the local logarithm. -/
theorem eventually_rotationOperatorDistance_sq_eq :
    ∀ᶠ U : (F →L[ℝ] F) in 𝓝 1, U ∈ unitary (F →L[ℝ] F) →
      rotationOperatorDistance U ^ 2 = rotationSpeedSq (localExpInverse (F →L[ℝ] F) U) := by
  let B := F →L[ℝ] F
  have hL := (contDiffAt_localExpInverse_one (B := B)).continuousAt.tendsto
  rw [localExpInverse_one] at hL
  have hsmall : ∀ᶠ U in 𝓝 (1 : B), ‖localExpInverse B U‖ < Real.pi :=
    (hL.eventually (Metric.ball_mem_nhds (0 : B) Real.pi_pos)).mono
      (fun _ h ↦ by simpa only [Metric.mem_ball, dist_zero_right] using h)
  filter_upwards [eventually_localExpInverse_right (B := B),
    eventually_localExpInverse_skew_of_unitary (B := B), hsmall] with U he hsk hsmall hu
  have h := rotationOperatorDistance_exp (hsk hu) hsmall.le
  rw [he] at h
  rw [h, Real.sq_sqrt (rotationSpeedSq_nonneg (hsk hu))]

omit [CompleteSpace F] in
theorem contDiff_rotationSpeedSq : ContDiff ℝ 2 (rotationSpeedSq : (F →L[ℝ] F) → ℝ) := by
  let b := stdOrthonormalBasis ℝ F
  have hEq : rotationSpeedSq = fun A : F →L[ℝ] F ↦ -(∑ i, ⟪b i, A (A (b i))⟫_ℝ) / 2 := by
    funext A
    rw [rotationSpeedSq, LinearMap.trace_eq_sum_inner _ b]
    rfl
  rw [hEq]
  have h : ContDiff ℝ 2 (fun A : F →L[ℝ] F ↦ ∑ i, ⟪b i, A (A (b i))⟫_ℝ) :=
    ContDiff.sum fun _ _ ↦ contDiff_const.inner ℝ
      (contDiff_id.clm_apply (contDiff_id.clm_apply contDiff_const))
  exact h.neg.div_const _

private theorem contDiff_banach_exp {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] : ContDiff ℝ 2 (exp : B → B) :=
  contDiff_iff_contDiffAt.mpr (fun U ↦ (exp_analytic (𝕂 := ℝ) U).contDiffAt)

/-- In the ambient operator chart, the product representing the displaced stabilizer fiber. -/
def planeFiberOperator (b : OrthonormalBasis ι ℝ F) (y w : F)
    (p : ℝ × stabilizerCoordinates b y) : F →L[ℝ] F :=
  exp (p.1 • planarGenerator y w) * exp (stabilizerOperator b y p.2)

@[simp]
theorem planeFiberOperator_zero (b : OrthonormalBasis ι ℝ F) (y w : F) :
    planeFiberOperator b y w 0 = 1 := by simp [planeFiberOperator]

theorem contDiff_planeFiberOperator (b : OrthonormalBasis ι ℝ F) (y w : F) :
    ContDiff ℝ 2 (planeFiberOperator b y w) := by
  unfold planeFiberOperator
  exact (contDiff_banach_exp.comp (contDiff_fst.smul contDiff_const)).mul
    (contDiff_banach_exp.comp ((stabilizerOperator b y).contDiff.comp contDiff_snd))

/-- A smooth ambient formula for the local squared distance of the fiber operator. -/
def planeFiberSquaredDistance (b : OrthonormalBasis ι ℝ F) (y w : F)
    (p : ℝ × stabilizerCoordinates b y) : ℝ :=
  rotationSpeedSq (localExpInverse (F →L[ℝ] F) (planeFiberOperator b y w p))

theorem contDiffAt_planeFiberSquaredDistance_zero (b : OrthonormalBasis ι ℝ F) (y w : F) :
    ContDiffAt ℝ 2 (planeFiberSquaredDistance b y w) 0 := by
  have hlocal : ContDiffAt ℝ 2 (localExpInverse (F →L[ℝ] F)) (planeFiberOperator b y w 0) := by
    rw [planeFiberOperator_zero]
    exact contDiffAt_localExpInverse_one
  exact contDiff_rotationSpeedSq.contDiffAt.comp 0
    (hlocal.comp 0 (contDiff_planeFiberOperator b y w).contDiffAt)

theorem planeFiberOperator_unitary (b : OrthonormalBasis ι ℝ F) (y w : F)
    (p : ℝ × stabilizerCoordinates b y) :
    planeFiberOperator b y w p ∈ unitary (F →L[ℝ] F) := by
  let : NormedAlgebra ℚ (F →L[ℝ] F) := .restrictScalars ℚ ℝ _
  unfold planeFiberOperator
  apply mul_mem
  · apply exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr ?_)
    rw [star_smul, star_trivial, star_planarGenerator, smul_neg]
  · exact exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr
      (stabilizerOperator_skew b y p.2))

theorem eventually_planeFiberSquaredDistance_eq (b : OrthonormalBasis ι ℝ F) (y w : F) :
    ∀ᶠ p in 𝓝 (0 : ℝ × stabilizerCoordinates b y),
      rotationOperatorDistance (planeFiberOperator b y w p) ^ 2 = planeFiberSquaredDistance b y w p := by
  have h := (contDiff_planeFiberOperator b y w).continuous.continuousAt (x := 0)
  rw [ContinuousAt, planeFiberOperator_zero] at h
  filter_upwards [h.eventually (eventually_rotationOperatorDistance_sq_eq (F := F))] with p hp
  exact hp (planeFiberOperator_unitary b y w p)

/-- On the unshifted stabilizer, the smooth squared distance is exactly the Euclidean
norm square of the stabilizer coordinates near zero. -/
theorem eventually_planeFiberSquaredDistance_zero_left (b : OrthonormalBasis ι ℝ F) (y w : F) :
    ∀ᶠ x in 𝓝 (0 : stabilizerCoordinates b y), planeFiberSquaredDistance b y w (0, x) = ‖x‖ ^ 2 := by
  have hG : Tendsto (stabilizerOperator b y) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using ((stabilizerOperator b y).continuous.continuousAt (x := 0)).tendsto
  filter_upwards [hG.eventually (eventually_localExpInverse_left (B := F →L[ℝ] F))] with x hx
  rw [planeFiberSquaredDistance, planeFiberOperator]
  change rotationSpeedSq (localExpInverse (F →L[ℝ] F)
    (exp ((0 : ℝ) • planarGenerator y w) * exp (stabilizerOperator b y x))) = _
  rw [zero_smul, exp_zero, one_mul, hx, stabilizerOperator_rotationSpeedSq]

/-- On the axis of the planar transport, squared rotation distance is the parameter square. -/
theorem eventually_planeFiberSquaredDistance_zero_right (b : OrthonormalBasis ι ℝ F)
    {y w : F} (hy : ‖y‖ = 1) (hw : ‖w‖ = 1) (hwy : ⟪w, y⟫_ℝ = 0) :
    ∀ᶠ l in 𝓝 (0 : ℝ), planeFiberSquaredDistance b y w (l, 0) = l ^ 2 := by
  let A := planarGenerator y w
  have hAc : Continuous (fun l : ℝ ↦ l • A) := continuous_id.smul continuous_const
  have hA : Tendsto (fun l : ℝ ↦ l • A) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using (hAc.continuousAt (x := (0 : ℝ))).tendsto
  filter_upwards [hA.eventually (eventually_localExpInverse_left (B := F →L[ℝ] F))] with l hl
  rw [planeFiberSquaredDistance, planeFiberOperator]
  change rotationSpeedSq (localExpInverse (F →L[ℝ] F)
    (exp (l • A) * exp (stabilizerOperator b y 0))) = _
  rw [map_zero, exp_zero, mul_one, hl, rotationSpeedSq_smul_of_skew (star_planarGenerator y w)]
  have hspeed : rotationSpeedSq A = 1 := planarGenerator_trace_normalization hy hw hwy
  rw [hspeed, mul_one]

/-- The smooth expression is minimized at the central planar rotation on each nearby
stabilizer slice. -/
theorem eventually_planeFiberSquaredDistance_ge_squared_angle (b : OrthonormalBasis ι ℝ F)
    {y w : F} (hy : ‖y‖ = 1) (hw : ‖w‖ = 1) (hyw : ⟪y, w⟫_ℝ = 0) :
    ∀ᶠ p in 𝓝 (0 : ℝ × stabilizerCoordinates b y),
      p.1 ^ 2 ≤ planeFiberSquaredDistance b y w p := by
  have h := (contDiff_planeFiberOperator b y w).continuous.continuousAt (x := 0)
  rw [ContinuousAt, planeFiberOperator_zero] at h
  have hsmall : ∀ᶠ p in 𝓝 (0 : ℝ × stabilizerCoordinates b y), |p.1| ≤ Real.pi := by
    have hfst : Tendsto (Prod.fst : ℝ × stabilizerCoordinates b y → ℝ) (𝓝 0) (𝓝 0) :=
      continuous_fst.continuousAt.tendsto
    exact (hfst.eventually (Metric.ball_mem_nhds (0 : ℝ) Real.pi_pos)).mono
      (fun p hp ↦ by
        have hp' : |p.1| < Real.pi := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hp
        exact hp'.le)
  filter_upwards [h.eventually (eventually_localExpInverse_right (B := F →L[ℝ] F)),
    h.eventually (eventually_localExpInverse_skew_of_unitary (B := F →L[ℝ] F)), hsmall]
    with p hE hA hpi
  let A := localExpInverse (F →L[ℝ] F) (planeFiberOperator b y w p)
  have hsk : star A = -A := hA (planeFiberOperator_unitary b y w p)
  let γ := skewExpPath A hsk
  have hLine := spherical_angle_le_orthogonalCurve_length γ.hasDerivAt_value γ.continuous_velocity
    γ.unitary_value hy (show (0 : ℝ) ≤ 1 by norm_num)
  change Real.arccos ⟪exp ((0 : ℝ) • A) y, exp ((1 : ℝ) • A) y⟫_ℝ ≤ γ.length at hLine
  rw [zero_smul, exp_zero, one_smul, show exp A = planeFiberOperator b y w p from hE] at hLine
  have hp : planeFiberOperator b y w p y = planarArc y w p.1 := by
    change exp (p.1 • planarGenerator y w) (exp (stabilizerOperator b y p.2) y) = _
    rw [exp_apply_of_apply_eq_zero (stabilizerOperator_apply_base b y p.2),
      exp_planarGenerator_apply_base hy hw hyw]
  change Real.arccos ⟪y, planeFiberOperator b y w p y⟫_ℝ ≤ γ.length at hLine
  rw [hp, planarArc, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hy, one_pow, mul_one, hyw, mul_zero, add_zero, ← Real.cos_abs,
    Real.arccos_cos (abs_nonneg _) hpi] at hLine
  change |p.1| ≤ (skewExpPath A hsk).length at hLine
  rw [skewExpPath_length] at hLine
  have hs := pow_le_pow_left₀ (abs_nonneg _) hLine 2
  rw [sq_abs, Real.sq_sqrt (rotationSpeedSq_nonneg hsk)] at hs
  exact hs

end

end YauGap.Rotation
