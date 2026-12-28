module

public import YauGap.Rotation.ExponentialOperatorDistance
public import YauGap.Rotation.ExponentialCoordinates
public import YauGap.Rotation.ExponentialStabilizer

@[expose] public section

open NormedSpace Filter
open scoped InnerProductSpace Topology Interval

namespace YauGap.Rotation

noncomputable section

variable {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F] [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional ℝ F] in
/-- Operator norms of orthogonal transformations are at most one. -/
theorem norm_unitary_le_one {U : F →L[ℝ] F} (hU : U ∈ unitary (F →L[ℝ] F)) :
    ‖U‖ ≤ 1 := by
  refine U.opNorm_le_bound zero_le_one fun x ↦ ?_
  rw [one_mul, norm_eq_sqrt_real_inner (U x), unitary_inner_apply hU, ← norm_eq_sqrt_real_inner]

/-- The length of an orthogonal path controls the Euclidean displacement of its
ambient operator. -/
theorem norm_path_endpoint_sub_le (p : SmoothRotationPath F) :
    ‖p.value 1 - p.value 0‖ ≤ p.length := by
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ p.hasDerivAt_value s) (p.continuous_velocity.intervalIntegrable (0 : ℝ) 1)
  have hv (s : ℝ) : ‖p.velocity s‖ ≤ orthogonalCurveSpeed p.value p.velocity s := by
    let A := star (p.value s) * p.velocity s
    have hA : star A = -A :=
      orthogonalCurve_bodyVelocity_skew (p.hasDerivAt_value s) p.unitary_value
    have hMul : p.value s * A = p.velocity s := by
      dsimp only [A]
      rw [← mul_assoc, (Unitary.mem_iff.mp (p.unitary_value s)).2, one_mul]
    calc
      _ = ‖p.value s * A‖ := congrArg norm hMul.symm
      _ ≤ ‖p.value s‖ * ‖A‖ := norm_mul_le _ _
      _ ≤ ‖A‖ := mul_le_of_le_one_left (norm_nonneg _) (norm_unitary_le_one (p.unitary_value s))
      _ ≤ _ := opNorm_le_rotationSpeed hA
  rw [← hFTC]
  apply (intervalIntegral.norm_integral_le_integral_norm (f := p.velocity) (show (0 : ℝ) ≤ 1 by norm_num)).trans
  have hcont := continuous_orthogonalCurveSpeed p.hasDerivAt_value p.continuous_velocity p.unitary_value
  exact intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 1 by norm_num)
    (p.continuous_velocity.norm.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _) (fun s _ ↦ hv s)

/-- Operator distance from the identity is at most the group distance on the path
component of the identity. -/
theorem norm_sub_one_le_rotationOperatorDistance {U : F →L[ℝ] F}
    (hpath : ∃ p : SmoothRotationPath F, p.value 0 = 1 ∧ p.value 1 = U) :
    ‖U - 1‖ ≤ rotationOperatorDistance U := by
  obtain ⟨p, h0, h1⟩ := hpath
  change ‖U - 1‖ ≤ sInf {r | ∃ p : SmoothRotationPath F, p.value 0 = 1 ∧ p.value 1 = U ∧ p.length = r}
  have hs : ({r : ℝ | ∃ p : SmoothRotationPath F, p.value 0 = 1 ∧ p.value 1 = U ∧ p.length = r} :
      Set ℝ).Nonempty := ⟨p.length, p, h0, h1, rfl⟩
  refine le_csInf hs ?_
  rintro r ⟨q, hq0, hq1, hqr⟩
  simpa only [hq0, hq1, hqr] using norm_path_endpoint_sub_le q

/-- A uniform neighborhood in which two orthogonal operators sending the base vector
to the same endpoint differ by a small stabilizer exponential. -/
theorem exists_small_stabilizer_coordinates (b : OrthonormalBasis ι ℝ F) (y : F)
    {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ U V : F →L[ℝ] F, ‖U - 1‖ < ε → ‖V - 1‖ < ε →
      U ∈ unitary (F →L[ℝ] F) → V ∈ unitary (F →L[ℝ] F) → U y = V y →
      ∃ x : stabilizerCoordinates b y, ‖x‖ < η ∧ U = V * exp (stabilizerOperator b y x) := by
  let B := F →L[ℝ] F
  have hL := (contDiffAt_localExpInverse_one (B := B)).continuousAt.tendsto
  rw [localExpInverse_one] at hL
  have hC : Continuous ((normalizedCoordinates b).symm : B → EuclideanSpace ℝ (ι × ι)) :=
    (normalizedCoordinates b).symm.toLinearMap.continuous_of_finiteDimensional
  have hT : Tendsto ((normalizedCoordinates b).symm ∘ localExpInverse B) (𝓝 1) (𝓝 0) := by
    have h := (hC.continuousAt (x := 0)).tendsto.comp hL
    simpa only [map_zero] using h
  have hSmall : ∀ᶠ U in 𝓝 (1 : B), ‖(normalizedCoordinates b).symm (localExpInverse B U)‖ < η :=
    (hT.eventually (Metric.ball_mem_nhds 0 hη)).mono (fun X h ↦ by
      change ‖((normalizedCoordinates b).symm ∘ localExpInverse B) X‖ < η
      simpa only [Metric.mem_ball, dist_zero_right] using h)
  obtain ⟨c, hc, hchart⟩ := exists_stabilizer_exp_chart_radius (F := F) y
  obtain ⟨δ, hδ, hcoords⟩ := Metric.eventually_nhds_iff_ball.mp hSmall
  let ε := min c δ / 2
  have hε : 0 < ε := half_pos (lt_min hc hδ)
  refine ⟨ε, hε, fun U V hU hV hu hv hy ↦ ?_⟩
  let W := star V * U
  have hvstar : star V ∈ unitary B := by
    refine Unitary.mem_iff.mpr ?_
    simpa only [star_star] using ⟨(Unitary.mem_iff.mp hv).2, (Unitary.mem_iff.mp hv).1⟩
  have hdiff : W - 1 = star V * (U - V) := by
    rw [mul_sub, (Unitary.mem_iff.mp hv).1]
  have hW : ‖W - 1‖ ≤ ‖U - 1‖ + ‖V - 1‖ := by
    rw [hdiff]
    have hnorm : ‖star V‖ ≤ 1 := norm_unitary_le_one hvstar
    calc
      _ ≤ ‖star V‖ * ‖U - V‖ := norm_mul_le _ _
      _ ≤ ‖U - V‖ := mul_le_of_le_one_left (norm_nonneg _) hnorm
      _ ≤ _ := by simpa only [sub_sub_sub_cancel_right] using norm_sub_le (U - 1) (V - 1)
  have hW' : ‖W - 1‖ < min c δ := by
    have h := hW.trans_lt (add_lt_add hU hV)
    change ‖W - 1‖ < min c δ / 2 + min c δ / 2 at h
    linarith
  have hWu : W ∈ unitary B := mul_mem hvstar hu
  have hWy : W y = y := by
    change (star V) (U y) = y
    rw [hy]
    exact congrArg (fun T : B ↦ T y) ((Unitary.mem_iff.mp hv).1)
  let A := localExpInverse B W
  obtain ⟨he, hs, hAy⟩ := hchart W (hW'.trans_le (min_le_left _ _)) hWu hWy
  obtain ⟨x, hx⟩ := exists_stabilizerOperator_eq b y hs hAy
  have hx' : (x : EuclideanSpace ℝ (ι × ι)) = (normalizedCoordinates b).symm A := by
    apply (normalizedCoordinates b).injective
    rw [LinearEquiv.apply_symm_apply]
    exact hx
  refine ⟨x, ?_, ?_⟩
  · change ‖(x : EuclideanSpace ℝ (ι × ι))‖ < η
    rw [hx']
    exact hcoords W (by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hW'.trans_le (min_le_right _ _))
  · rw [hx, he]
    change U = V * (star V * U)
    rw [← mul_assoc, (Unitary.mem_iff.mp hv).2, one_mul]

end

end YauGap.Rotation
