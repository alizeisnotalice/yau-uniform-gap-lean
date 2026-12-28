module

public import YauGap.Rotation.ExponentialFiberCapture
public import YauGap.Rotation.ExponentialStabilizerHaar
public import YauGap.Rotation.ExponentialDimension

@[expose] public section

open Filter MeasureTheory Metric NormedSpace Set
open scoped ENNReal Topology

namespace YauGap.Rotation

noncomputable section

variable {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [FiniteDimensional ℝ F] [Fintype ι] [DecidableEq ι]

/-- The closed rotation ball in the identity component of the orthogonal group. -/
def shortRotationBall (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [FiniteDimensional ℝ F] (t : ℝ) :
    Set (orthogonalStabilizer (0 : F)) :=
  {U | (∃ p : SmoothRotationPath F, p.value 0 = 1 ∧ p.value 1 = stabilizerValue 0 U) ∧
     rotationOperatorDistance (stabilizerValue 0 U) ≤ t}

/-- At small radii the actual rotation ball is the exponential of the closed ball for
the normalized trace norm on the full Lie algebra. -/
theorem exists_shortRotationBall_eq_exp_image (b : OrthonormalBasis ι ℝ F) :
    ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → t < δ →
      shortRotationBall F t = stabilizerExp b 0 '' closedBall 0 t := by
  obtain ⟨ε, hε, hcap⟩ :=
    exists_small_stabilizer_coordinates b (0 : F) Real.pi_pos
  refine ⟨min ε Real.pi, lt_min hε Real.pi_pos, fun t ht hδ ↦ ?_⟩
  have htε := hδ.trans_le (min_le_left ε Real.pi)
  have htp := hδ.trans_le (min_le_right ε Real.pi)
  ext U
  constructor
  · intro hU
    have hpath := hU.1
    let A := stabilizerValue (0 : F) U
    have hunit : A ∈ unitary (F →L[ℝ] F) := U.1.property
    obtain ⟨x, hx, he⟩ := hcap A 1
      ((norm_sub_one_le_rotationOperatorDistance hpath).trans_lt (hU.2.trans_lt htε))
      (by simpa using hε) hunit (one_mem _) (by simp)
    have hA : A = exp (stabilizerOperator b (0 : F) x) := by simpa only [one_mul] using he
    have hd : rotationOperatorDistance A = ‖x‖ := by
      rw [hA, rotationOperatorDistance_exp (stabilizerOperator_skew b 0 x)
        ((norm_stabilizerOperator_le b 0 x).trans hx.le), stabilizerOperator_rotationSpeedSq,
        Real.sqrt_sq (norm_nonneg _)]
    have hxt : ‖x‖ ≤ t := hd ▸ (show rotationOperatorDistance A ≤ t from hU.2)
    refine ⟨x, ?_, (isometry_stabilizerValue 0).injective ?_⟩
    · simpa only [mem_closedBall, dist_zero_right] using hxt
    · exact hA.symm
  · rintro ⟨x, hx, rfl⟩
    have hx' : ‖x‖ ≤ t := by simpa only [mem_closedBall, dist_zero_right] using hx
    let A := stabilizerOperator b (0 : F) x
    have hskew := stabilizerOperator_skew b 0 x
    change (∃ p : SmoothRotationPath F, p.value 0 = 1 ∧ p.value 1 = exp A) ∧
      rotationOperatorDistance (exp A) ≤ t
    constructor
    · refine ⟨skewExpPath A hskew, ?_, ?_⟩
      · change exp ((0 : ℝ) • A) = 1
        rw [zero_smul, exp_zero]
      · change exp ((1 : ℝ) • A) = exp A
        rw [one_smul]
    · rw [rotationOperatorDistance_exp hskew
        ((norm_stabilizerOperator_le b 0 x).trans (hx'.trans htp.le)),
        stabilizerOperator_rotationSpeedSq, Real.sqrt_sq (norm_nonneg _)]
      exact hx'

omit [Fintype ι] [DecidableEq ι] in
/-- Haar volume of a small actual rotation ball has the full Lie-algebra power of its
radius. In particular the normalizing mass is positive at every positive short radius. -/
theorem shortRotationBall_haar_mass (n : ℕ) (b : OrthonormalBasis (Fin (n + 2)) ℝ F)
    {μ : Measure (orthogonalStabilizer (0 : F))} [Measure.IsHaarMeasure μ] :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧
      ∀ t : ℝ, 0 < t → t < δ →
        MeasurableSet (shortRotationBall F t) ∧
        c * t ^ rotationDim n ≤ (μ (shortRotationBall F t)).toReal ∧
        (μ (shortRotationBall F t)).toReal ≤ C * t ^ rotationDim n := by
  obtain ⟨δ, hδ, hball⟩ := exists_shortRotationBall_eq_exp_image b
  obtain ⟨u, hu, _, _, _, a, b₁, ha, hat, hb, hbt, hcomp⟩ :=
    exists_stabilizer_haar_chart b (0 : F) (μ := μ)
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.mp hu
  let E := stabilizerCoordinates b (0 : F)
  have hdim : Module.finrank ℝ E = rotationDim n := finrank_stabilizerCoordinates_zero_axis n b
  have hdimpos : 0 < rotationDim n := Nat.choose_pos (by omega)
  let : Nontrivial E := Module.finrank_pos_iff.mp (hdim.symm ▸ hdimpos)
  let V := (volume (closedBall (0 : E) 1)).toReal
  have hV : 0 < V := ENNReal.toReal_pos
    ((isOpen_ball.measure_pos volume (show (ball (0 : E) 1).Nonempty from
      ⟨0, mem_ball_self zero_lt_one⟩)).trans_le (measure_mono ball_subset_closedBall)).ne' 
    (isCompact_closedBall (0 : E) 1).measure_lt_top.ne
  have ha₀ : 0 < a.toReal := ENNReal.toReal_pos ha.ne' hat
  have hb₀ : 0 < b₁.toReal := ENNReal.toReal_pos hb.ne' hbt
  refine ⟨min δ r, V / a.toReal, b₁.toReal * V, lt_min hδ hr,
    div_pos hV ha₀, mul_pos hb₀ hV, ?_⟩
  intro t ht ht'
  have he := hball t ht.le (ht'.trans_le (min_le_left _ _))
  have hsub : closedBall (0 : E) t ⊆ u := fun x hx ↦ hru
    (Metric.closedBall_subset_ball (ht'.trans_le (min_le_right _ _)) hx)
  obtain ⟨h₁, h₂⟩ := hcomp _ hsub
  rw [← he] at h₁ h₂
  have htfin : μ (shortRotationBall F t) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top μ univ) (measure_mono (subset_univ _))
  have hvol := closedBall_realVolume (0 : E) ht.le
  rw [hdim] at hvol
  have hlow := ENNReal.toReal_mono (ENNReal.mul_ne_top hat htfin) h₁
  have hupp := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hbt ((isCompact_closedBall (0 : E) t).measure_lt_top.ne)) h₂
  rw [ENNReal.toReal_mul, hvol] at hlow hupp
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    exact ((isCompact_closedBall (0 : E) t).image (continuous_stabilizerExp b 0)).isClosed.measurableSet
  · rw [mul_comm a.toReal] at hlow
    calc
      V / a.toReal * t ^ rotationDim n = t ^ rotationDim n * V / a.toReal := by ring
      _ ≤ (μ (shortRotationBall F t)).toReal := by
        exact (div_le_iff₀ ha₀).2 hlow
  · refine hupp.trans_eq ?_
    change b₁.toReal * (t ^ rotationDim n * V) = b₁.toReal * V * t ^ rotationDim n
    ring

end

end YauGap.Rotation
