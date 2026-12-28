module
public import YauGap.Hodge.GradientJetEstimate
public import YauGap.Rotation.ExponentialPoissonScalarDistribution

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
set_option maxHeartbeats 1500000

theorem increment_gradientJet_L2 (hn : 0 < n) (f : SmoothSphereTests n) :
    ‖oneFormJetL2 (gradient f.val) (smooth_gradient_contDiff f.property)‖^2 ≤
      (∫ q, (roundLaplacian f.val q)^2 ∂sphereVolume n) := by
  let V := gradient f.val
  let W := radialTangentField V
  let S := sphere (0 : LocalAmbient n) 1
  let μ : Measure (LocalAmbient n) := μHE[n + 1]
  have hV : ContDiff ℝ ∞ V := smooth_gradient_contDiff f.property
  have hμ : sphereVolume n = μ.restrict S := sphereVolume_eq_hausdorff_restrict n
  have hS (q : LocalAmbient n) (hq : q ∈ S) : ‖q‖ = 1 := by
    simpa only [S, mem_sphere, dist_zero_right] using hq
  have hN (q : LocalAmbient n) (hq : q ∈ S) : q ≠ 0 := by
    intro h
    have he := hS q hq
    simp [h] at he
  have hW : IntegrableOn (fun q => ‖W q‖ ^ 2) S μ :=
    integrableOn_unitSphere_of_continuousAt fun q hq =>
      (contDiffAt_radialTangentField (hN q hq) hV.contDiffAt).continuousAt.norm.pow 2
  have hCover : IntegrableOn (fun q => ‖W q‖ ^ 2 + covariantEnergy V q) S μ := by
    have hI := (memLp_two_iff_integrable_sq_norm (memLp_oneFormJetRep hV).aestronglyMeasurable).mp
      (memLp_oneFormJetRep hV)
    rw [hμ] at hI
    exact hI.congr (Eventually.of_forall (oneFormJetRep_norm_sq V))
  have hC : IntegrableOn (covariantEnergy V) S μ :=
    (hCover.sub hW).congr (Eventually.of_forall fun q => by
      change ‖W q‖ ^ 2 + covariantEnergy V q - ‖W q‖ ^ 2 = covariantEnergy V q
      ring)
  have hB := integrated_oneForm_bochner hV
  have hZero : (∫ q in S, exteriorEnergy V q ∂μ) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun q hq =>
      exteriorEnergy_gradient (((SmoothSphereTests.smooth f).contDiffAt (x := q)).of_le (by simp)) (hS q hq)
  have hGreen : (∫ q in S, sphereDivergence W q ^ 2 ∂μ) =
      ∫ q in S, roundLaplacian f.val q ^ 2 ∂μ := by
    apply setIntegral_congr_fun isClosed_sphere.measurableSet
    intro q hq
    change sphereDivergence (radialTangentField (gradient f.val)) q ^ 2 = _
    rw [sphereDivergence_radialGradient f.property (hS q hq)]
  have hBochner : (∫ q in S, covariantEnergy V q ∂μ) + (n : ℝ) * (∫ q in S, ‖W q‖ ^ 2 ∂μ) =
      ∫ q in S, roundLaplacian f.val q ^ 2 ∂μ := by
    change (∫ q in S, covariantEnergy V q ∂μ) + (n : ℝ) * (∫ q in S, ‖W q‖ ^ 2 ∂μ) =
      (∫ q in S, exteriorEnergy V q ∂μ) + (∫ q in S, sphereDivergence W q ^ 2 ∂μ) at hB
    rwa [hZero, zero_add, hGreen] at hB
  have hN0 : 0 ≤ ∫ q in S, ‖W q‖ ^ 2 ∂μ :=
    setIntegral_nonneg isClosed_sphere.measurableSet (fun _ _ => sq_nonneg _)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [oneFormJetL2_norm_sq hV,hμ]
  change (∫ q in S, ‖W q‖ ^ 2 + covariantEnergy V q ∂μ) ≤ _
  rw [integral_add hW hC]
  linarith [mul_le_mul_of_nonneg_right hn' hN0]

/-- Actual integration by parts on the whole round sphere, with no
harmonicity restriction on either smooth function. -/
theorem increment_round_green {b f:LocalAmbient n→ℝ}(hb:ContDiff ℝ ∞ b)(hf:ContDiff ℝ ∞ f):
    (∫x,f x*(-roundLaplacian b x)∂sphereVolume n)=
      ∫x,⟪roundGradient f x,roundGradient b x⟫_ℝ∂sphereVolume n:=by
  have hB:ContDiff ℝ ∞ (roundGradient b):=contDiff_iff_contDiffAt.mpr fun q=>
    contDiffAt_sphereProjectedGradient_of_contDiffAt hb.contDiffAt
  have hEq:=integrationByParts_roundField (W:=roundGradient b) (fun q _=>hB.contDiffAt)
    (fun q hq=>inner_sphereProjectedGradient_position hq) hf
  rw [sphereVolume_eq_hausdorff_restrict]
  unfold roundLaplacian at *
  simp_rw [mul_neg,integral_neg]
  exact hEq.symm

end YauGap.Rotation
