module

public import YauGap.Rotation.Exponential
public import YauGap.Rotation.ExponentialCoordinates

@[expose] public section

open NormedSpace MeasureTheory Metric Set
open scoped InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F] [Fintype ι] [DecidableEq ι]

/-- The projected infinitesimal motion of `z` in normalized stabilizer coordinates. -/
def projectedStabilizerMotion (b : OrthonormalBasis ι ℝ F) (y u z : F) :
    stabilizerCoordinates b y →L[ℝ] F :=
  ((ContinuousLinearMap.id ℝ F - (innerSL ℝ u).smulRight u).comp
    (ContinuousLinearMap.apply ℝ F z)).comp (stabilizerOperator b y)

theorem projectedStabilizerMotion_apply (b : OrthonormalBasis ι ℝ F) (y u z : F)
    (x : stabilizerCoordinates b y) :
    projectedStabilizerMotion b y u z x = perpComponent u (stabilizerOperator b y x z) := by
  change stabilizerOperator b y x z - ⟪u, stabilizerOperator b y x z⟫_ℝ • u = _
  rw [perpComponent, real_inner_comm u]

/-- Angular average for the actual operator exponential in the infinitesimal stabilizer.

The coordinate section and the coefficient density are supplied by the geometric Haar
disintegration. All exponential, projection and Taylor estimates are proved here. -/
theorem angular_average_stabilizer_exp (b : OrthonormalBasis ι ℝ F)
    (hF : 3 < Module.finrank ℝ F) {y u z : F}
    (hu : ‖u‖ = 1) (hz : ‖z‖ = 1) (hyz : ⟪z, y⟫_ℝ = 0)
    {r κ a bρ : ℝ} (hr : 0 < r) (hκ : 1 ≤ κ) (ha : 0 < a)
    (hsmall : 4 * r ^ 2 ≤ (1 / 4 : ℝ) ^ Module.finrank ℝ (stabilizerCoordinates b y) / 16)
    (hlarge : 2 * (κ * r) ≤ 1)
    {s : Set (stabilizerCoordinates b y)} (hs : MeasurableSet s)
    (hinner : closedBall 0 r ⊆ s) (houter : s ⊆ closedBall 0 (κ * r))
    {ρ : stabilizerCoordinates b y → ℝ} (hρ : IntegrableOn ρ s)
    (hrho_bounds : ∀ x ∈ s, a ≤ ρ x ∧ ρ x ≤ bρ) :
    let d := Module.finrank ℝ (stabilizerCoordinates b y)
    let avg := (∫ x in s, ρ x * (1 - ⟪u, exp (stabilizerOperator b y x) z⟫_ℝ ^ 2)) /
      (∫ x in s, ρ x)
    (a / (bρ * κ ^ d)) * ((1 - ⟪u, z⟫_ℝ ^ 2) / 2 + (1 / 4 : ℝ) ^ d * r ^ 2 / 16) ≤ avg ∧
      avg ≤ 2 * (1 - ⟪u, z⟫_ℝ ^ 2) + 8 * (κ * r) ^ 2 := by
  let E := stabilizerCoordinates b y
  let G := stabilizerOperator b y
  let L := projectedStabilizerMotion b y u z
  let R : E → F := projectedExpRemainder u z ∘ G
  have hLx (x : E) : L x = perpComponent u (G x z) := projectedStabilizerMotion_apply b y u z x
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun x ↦ ?_
    rw [hLx, one_mul]
    calc
      _ ≤ ‖G x z‖ := norm_perpComponent_le hu _
      _ ≤ ‖G x‖ * ‖z‖ := (G x).le_opNorm _
      _ ≤ _ := by rw [hz, mul_one]; exact norm_stabilizerOperator_le b y x
  obtain ⟨A, hAy, hAinner, hSpeed, hAperp⟩ := exists_stabilizer_generator hF hz hyz
  have hAstar : star A = -A := by
    ext w
    apply ext_inner_left ℝ
    intro v
    change ⟪v, (A.adjoint) w⟫_ℝ = ⟪v, -(A w)⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right, inner_neg_right, hAinner]
  obtain ⟨v, hv⟩ := exists_stabilizerOperator_eq b y hAstar hAy
  have hv' : ‖v‖ ^ 2 = 1 :=
    (stabilizerOperator_rotationSpeedSq b y v).symm.trans
      (show rotationSpeedSq (G v) = 1 by rw [show G v = A from hv]; exact hSpeed)
  have hv₁ : ‖v‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hv'
  have hLv : ‖L v‖ = 1 := by rw [hLx, show G v = A from hv]; exact hAperp
  let : Nontrivial E := nontrivial_of_ne v 0 (by intro h; rw [h, norm_zero] at hv₁; exact zero_ne_one hv₁)
  have hR : Continuous R := (continuous_projectedExpRemainder u z).comp G.continuous
  have hRem (x : E) (hx : x ∈ s) : ‖R x‖ ≤ 2 * ‖x‖ ^ 2 := by
    have hxx : ‖x‖ ≤ κ * r := by simpa [dist_zero_right] using houter hx
    have hGx : ‖G x‖ ≤ ‖x‖ := norm_stabilizerOperator_le b y x
    have hsmallG : ‖G x‖ ≤ 1 / 2 := by linarith
    exact (norm_projectedExpRemainder_le hu hz _ hsmallG).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hGx 2) (by norm_num))
  have hnorm (x : E) : ‖exp (G x) z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
      inner_exp_skew (stabilizerOperator_skew b y x), real_inner_self_eq_norm_sq, hz]
  have hExpand (x : E) :
      perpComponent u z + L x + R x = perpComponent u (exp (G x) z) := by
    rw [hLx]
    exact (perpComponent_exp u z (G x)).symm
  have hweight : IntegrableOn (fun x : E ↦ ρ x * ‖perpComponent u z + L x + R x‖ ^ 2) s := by
    have hcont : Continuous (fun x : E ↦ ‖perpComponent u z + L x + R x‖ ^ 2) :=
      ((continuous_const.add L.continuous).add hR).norm.pow 2
    refine hρ.mul_bdd (c := 1) hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    have hpoint := (norm_perpComponent_le hu (exp (G x) z)).trans_eq (hnorm x)
    rw [hExpand, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hpoint 2
  have hsmall' : (2 : ℝ) ^ 2 * r ^ 2 ≤ (1 / 4 : ℝ) ^ Module.finrank ℝ E / 16 := by
    norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact hsmall
  have hmain := angular_average_on_local_fiber (perpComponent u z) L hL hv₁ hLv hr hκ
    (by norm_num : (0 : ℝ) ≤ 2) ha hsmall' hlarge hs hinner houter hR.continuousOn
    hRem hρ hweight hrho_bounds
  simpa only [angular_sq_eq hu hz, hExpand, fun x : E ↦ angular_sq_eq hu (hnorm x), G, E]
    using hmain

end

end YauGap.Rotation
