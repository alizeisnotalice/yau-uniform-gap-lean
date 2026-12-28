module

public import YauGap.Rotation.ExponentialGroupBall
public import YauGap.Rotation.ExponentialQuadratic

@[expose] public section

open Filter Metric NormedSpace Set
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Rotation

noncomputable section

variable {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [FiniteDimensional ℝ F] [Fintype ι] [DecidableEq ι]

/-- The actual stabilizer, viewed inside the full orthogonal group. -/
def stabilizerInclusion (y : F) : orthogonalStabilizer y →* orthogonalStabilizer (0 : F) where
  toFun U := ⟨U.1, map_zero (stabilizerValue y U)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The planar transport, regarded as an element of the ambient operator group. -/
def planeRotation (y w : F) (l : ℝ) : orthogonalStabilizer (0 : F) := by
  let : NormedAlgebra ℚ (F →L[ℝ] F) := .restrictScalars ℚ ℝ _
  let A := l • planarGenerator y w
  have hA : star A = -A := by
    dsimp [A]
    rw [star_smul, star_trivial, star_planarGenerator, smul_neg]
  exact ⟨⟨exp A, exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr hA)⟩,
    map_zero (exp A)⟩

/-- The part of the actual stabilizer whose planar translate lies in a short group ball. -/
def shortFiberSection (y w : F) (t l : ℝ) : Set (orthogonalStabilizer y) :=
  {U | planeRotation y w l * stabilizerInclusion y U ∈ shortRotationBall F t}

theorem eventually_has_path_of_unitary :
    ∀ᶠ U : F →L[ℝ] F in 𝓝 1, U ∈ unitary (F →L[ℝ] F) →
      ∃ p : SmoothRotationPath F, p.value 0 = 1 ∧ p.value 1 = U := by
  filter_upwards [eventually_localExpInverse_right (B := F →L[ℝ] F),
    eventually_localExpInverse_skew_of_unitary (B := F →L[ℝ] F)] with U hU hs hu
  let A := localExpInverse (F →L[ℝ] F) U
  refine ⟨skewExpPath A (hs hu), ?_, ?_⟩
  · change exp ((0 : ℝ) • A) = 1
    rw [zero_smul, exp_zero]
  · change exp ((1 : ℝ) • A) = U
    rw [one_smul]
    exact hU

theorem rotationOperatorDistance_nonneg_of_has_path {U : F →L[ℝ] F}
    (hp : ∃ p : SmoothRotationPath F, p.value 0 = 1 ∧ p.value 1 = U) :
    0 ≤ rotationOperatorDistance U := (norm_nonneg _).trans
      (norm_sub_one_le_rotationOperatorDistance hp)

/-- On a fixed small coordinate neighborhood the genuine translated fiber is exactly
the exponential image of the sublevel set of the smooth local distance formula. -/
theorem exists_shortFiberSection_coordinates (b : OrthonormalBasis ι ℝ F)
    {y w : F} (hy : ‖y‖ = 1) (hw : ‖w‖ = 1) (hyw : ⟪y, w⟫_ℝ = 0)
    {u : Set (stabilizerCoordinates b y)} (hu : u ∈ 𝓝 0) :
    ∃ η δ : ℝ, 0 < η ∧ 0 < δ ∧ ball 0 η ⊆ u ∧
      ∀ t l : ℝ, 0 < t → t < δ → 0 ≤ l → l ≤ t →
        let S := {x ∈ ball (0 : stabilizerCoordinates b y) η |
          planeFiberSquaredDistance b y w (l, x) ≤ t ^ 2}
        MeasurableSet S ∧
        shortFiberSection y w t l = stabilizerExp b y '' S ∧
        (∀ x ∈ ball (0 : stabilizerCoordinates b y) η,
          l ^ 2 + (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ planeFiberSquaredDistance b y w (l, x) ∧
            planeFiberSquaredDistance b y w (l, x) ≤ l ^ 2 + (3 / 2 : ℝ) * ‖x‖ ^ 2) ∧
        closedBall (0 : stabilizerCoordinates b y) (√(t ^ 2 - l ^ 2) / √(3 / 2 : ℝ)) ⊆ ball 0 η := by
  let E := stabilizerCoordinates b y
  let A := planarGenerator y w
  let Q := planeFiberSquaredDistance b y w
  let G := planeFiberOperator b y w
  have hGc : Tendsto G (𝓝 (0 : ℝ × E)) (𝓝 (1 : F →L[ℝ] F)) := by
    simpa only [planeFiberOperator_zero] using
      ((contDiff_planeFiberOperator b y w).continuous.continuousAt (x := (0 : ℝ × E))).tendsto
  have hnear : ∀ᶠ p : ℝ × E in 𝓝 0,
      (∃ γ : SmoothRotationPath F, γ.value 0 = 1 ∧ γ.value 1 = G p) ∧
      rotationOperatorDistance (G p) ^ 2 = Q p ∧ ContinuousAt Q p := by
    filter_upwards [hGc.eventually (eventually_has_path_of_unitary (F := F)),
      eventually_planeFiberSquaredDistance_eq b y w,
      (contDiffAt_planeFiberSquaredDistance_zero b y w).eventually (by decide)]
      with p hpath he hcont
    have hc : ContDiffAt ℝ 2 Q p := hcont
    exact ⟨hpath (planeFiberOperator_unitary b y w p), he, hc.continuousAt⟩
  obtain ⟨R, hR, hnear'⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  obtain ⟨T, hT, hQ⟩ := exists_planeFiber_quadratic_radius b hy hw hyw
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.mp hu
  let η := min r (min R T)
  have hη : 0 < η := lt_min hr (lt_min hR hT)
  have hηR : η ≤ R := (min_le_right _ _).trans (min_le_left _ _)
  have hηT : η ≤ T := (min_le_right _ _).trans (min_le_right _ _)
  have hηr : η ≤ r := min_le_left _ _
  obtain ⟨ε, hε, hcapture⟩ := exists_small_stabilizer_coordinates b y hη
  let δ := min η (min ε Real.pi)
  have hδ : 0 < δ := lt_min hη (lt_min hε Real.pi_pos)
  refine ⟨η, δ, hη, hδ, fun _ hx ↦ hru (ball_subset_ball hηr hx), ?_⟩
  intro t l ht htδ hl hlt
  have htη : t < η := htδ.trans_le (min_le_left _ _)
  have htε : t < ε := htδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hlη : |l| < η := (abs_of_nonneg hl).symm ▸ hlt.trans_lt htη
  have hdata (x : E) (hx : x ∈ ball (0 : E) η) :=
    hnear' (l, x) (by
      rw [mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
      exact ⟨hlη.trans_le hηR, (mem_ball_zero_iff.mp hx).trans_le hηR⟩)
  have hqBounds (x : E) (hx : x ∈ ball (0 : E) η) :
      l ^ 2 + (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ Q (l, x) ∧ Q (l, x) ≤ l ^ 2 + (3 / 2 : ℝ) * ‖x‖ ^ 2 := by
    rw [← (hdata x hx).2.1]
    exact hQ l x (hlη.trans_le hηT) ((mem_ball_zero_iff.mp hx).trans_le hηT)
  let S : Set E := {x ∈ ball (0 : E) η | Q (l, x) ≤ t ^ 2}
  have hQc : ContinuousOn (fun x : E ↦ Q (l, x)) (ball 0 η) := by
    intro x hx
    exact ((hdata x hx).2.2.comp (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hSo : IsOpen (ball (0 : E) η ∩ (fun x : E ↦ Q (l, x)) ⁻¹' Ioi (t ^ 2)) :=
    hQc.isOpen_inter_preimage isOpen_ball isOpen_Ioi
  have hSm : MeasurableSet S := by
    have he : S = ball (0 : E) η \ (ball (0 : E) η ∩ (fun x : E ↦ Q (l, x)) ⁻¹' Ioi (t ^ 2)) := by
      ext x
      simp only [S, mem_ofPred_eq, Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_Ioi]
      exact ⟨fun ⟨hx, hq⟩ ↦ ⟨hx, fun h ↦ (not_lt_of_ge hq) h.2⟩,
        fun ⟨hx, hq⟩ ↦ ⟨hx, le_of_not_gt (fun h ↦ hq ⟨hx, h⟩)⟩⟩
    rw [he]
    exact isOpen_ball.measurableSet.diff hSo.measurableSet
  refine ⟨hSm, ?_, hqBounds, ?_⟩
  · ext U
    let V := exp (l • A)
    let W := V * stabilizerValue y U
    have hWUnitary : W ∈ unitary (F →L[ℝ] F) :=
      (planeRotation y w l * stabilizerInclusion y U).1.property
    have hVUnitary : V ∈ unitary (F →L[ℝ] F) := (planeRotation y w l).1.property
    have hVskew : star (l • A) = -(l • A) := by
      rw [star_smul, star_trivial, star_planarGenerator, smul_neg]
    have hWy : W y = V y := congrArg (fun z : F ↦ V z) U.property
    have hVnorm : ‖V - 1‖ ≤ l := by
      let p := skewExpPath (l • A) hVskew
      have hp := norm_path_endpoint_sub_le p
      change ‖exp ((1 : ℝ) • (l • A)) - exp ((0 : ℝ) • (l • A))‖ ≤ p.length at hp
      have hs : rotationSpeedSq A = 1 := planarGenerator_trace_normalization hy hw
        (by rwa [real_inner_comm])
      rw [one_smul, zero_smul, exp_zero, skewExpPath_length, rotationSpeedSq_smul_of_skew
        (star_planarGenerator y w), hs, mul_one, Real.sqrt_sq hl] at hp
      exact hp
    constructor
    · intro hU
      have hpath : ∃ p : SmoothRotationPath F, p.value 0 = 1 ∧ p.value 1 = W := hU.1
      have hdist : rotationOperatorDistance W ≤ t := hU.2
      have hnorm := (norm_sub_one_le_rotationOperatorDistance hpath).trans_lt (hdist.trans_lt htε)
      obtain ⟨x, hx, he⟩ := hcapture W V hnorm (hVnorm.trans_lt (hlt.trans_lt htε))
        hWUnitary hVUnitary hWy
      have he' : G (l, x) = W := he.symm
      have hx' : x ∈ ball (0 : E) η := mem_ball_zero_iff.mpr hx
      have hq : Q (l, x) ≤ t ^ 2 := by
        rw [← (hdata x hx').2.1, he']
        exact pow_le_pow_left₀ (rotationOperatorDistance_nonneg_of_has_path hpath) hdist 2
      refine ⟨x, ⟨hx', hq⟩, (isometry_stabilizerValue y).injective ?_⟩
      change exp (stabilizerOperator b y x) = stabilizerValue y U
      have hc := congrArg (fun Z : F →L[ℝ] F ↦ star V * Z) he
      change star V * (V * stabilizerValue y U) = star V * (V * exp (stabilizerOperator b y x)) at hc
      simpa only [← mul_assoc, (Unitary.mem_iff.mp hVUnitary).1, one_mul] using hc.symm
    · rintro ⟨x, ⟨hx, hq⟩, rfl⟩
      have hpath := (hdata x hx).1
      have hq' : rotationOperatorDistance (G (l, x)) ^ 2 ≤ t ^ 2 :=
        (hdata x hx).2.1.trans_le hq
      have hd : rotationOperatorDistance (G (l, x)) ≤ t :=
        le_of_pow_le_pow_left₀ two_ne_zero ht.le hq'
      exact ⟨hpath, hd⟩
  · apply closedBall_subset_ball
    have hs₁ : √(t ^ 2 - l ^ 2) ≤ t :=
      (Real.sqrt_le_sqrt (sub_le_self (t ^ 2) (sq_nonneg l))).trans_eq (Real.sqrt_sq ht.le)
    have hs₂ : 1 ≤ √(3 / 2 : ℝ) := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 3 / 2 by norm_num)
    exact ((div_le_self (Real.sqrt_nonneg _) hs₂).trans hs₁).trans_lt htη

end

end YauGap.Rotation
