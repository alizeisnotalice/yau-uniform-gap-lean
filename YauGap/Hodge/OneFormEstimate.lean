module

public import YauGap.Hodge.GradientJetEstimate

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

theorem oneFormJetL2_norm_sq_le {V : LocalAmbient n → LocalAmbient n}
    (hn : 0 < n) (hV : ContDiff ℝ ∞ V) :
    ‖oneFormJetL2 V hV‖ ^ 2 ≤
      (∫ q, exteriorEnergy V q ∂sphereVolume n) +
        (sphereVolume n).real univ * ‖roundDivergenceMap V hV‖ ^ 2 := by
  let W := radialTangentField V
  let μ : Measure (LocalAmbient n) := μHE[n + 1]
  let S := sphere (0 : LocalAmbient n) 1
  let d := roundDivergenceMap V hV
  have hμ : sphereVolume n = μ.restrict S := sphereVolume_eq_hausdorff_restrict n
  have hI : IntegrableOn (fun q => ‖W q‖ ^ 2 + covariantEnergy V q) S μ := by
    have hI := (memLp_two_iff_integrable_sq_norm (memLp_oneFormJetRep hV).aestronglyMeasurable).mp
      (memLp_oneFormJetRep hV)
    rw [hμ] at hI
    exact hI.congr (Eventually.of_forall (oneFormJetRep_norm_sq V))
  have hS (q : LocalAmbient n) (hq : q ∈ S) : q ≠ 0 := by
    have hq1 : ‖q‖ = 1 := by simpa only [S, mem_sphere, dist_zero_right] using hq
    intro h
    simp [h] at hq1
  have hW (q : LocalAmbient n) (hq : q ∈ S) : ContDiffAt ℝ ∞ W q :=
    contDiffAt_radialTangentField (hS q hq) hV.contDiffAt
  have hIW : IntegrableOn (fun q => ‖W q‖ ^ 2) S μ :=
    integrableOn_unitSphere_of_continuousAt (fun q hq => (hW q hq).continuousAt.norm.pow 2)
  have hIC : IntegrableOn (covariantEnergy V) S μ :=
    (hI.sub hIW).congr (Eventually.of_forall fun q => by
      change ‖W q‖ ^ 2 + covariantEnergy V q - ‖W q‖ ^ 2 = covariantEnergy V q
      ring)
  have hB := integrated_oneForm_bochner hV
  change (∫ q in S, covariantEnergy V q ∂μ) + (n : ℝ) * (∫ q in S, ‖W q‖ ^ 2 ∂μ) =
    (∫ q in S, exteriorEnergy V q ∂μ) + (∫ q in S, sphereDivergence W q ^ 2 ∂μ) at hB
  have hDiv : (∫ q in S, sphereDivergence W q ^ 2 ∂μ) ≤ (μ.restrict S).real univ * ‖d‖ ^ 2 := by
    have he : (∫ q in S, sphereDivergence W q ^ 2 ∂μ) ≤ ∫ _ in S, ‖d‖ ^ 2 ∂μ := by
      apply setIntegral_mono_on
        (integrableOn_unitSphere_of_continuousAt fun q hq =>
          (continuousAt_sphereDivergence_of_contDiffAt ((hW q hq).of_le (by simp))).pow 2)
        (integrableOn_const (C := (‖d‖ ^ 2 : ℝ)) measure_unitSphere_ne_top)
        isClosed_sphere.measurableSet
      intro q hq
      have hIneq : ‖sphereDivergence W q‖ ≤ ‖d‖ := d.norm_coe_le_norm ⟨q, hq⟩
      change sphereDivergence W q ^ 2 ≤ ‖d‖ ^ 2
      rw [← sq_abs (sphereDivergence W q)]
      exact pow_le_pow_left₀ (abs_nonneg _) hIneq _
    simpa only [integral_const, smul_eq_mul] using he
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hN : 0 ≤ ∫ q in S, ‖W q‖ ^ 2 ∂μ :=
    setIntegral_nonneg isClosed_sphere.measurableSet (fun _ _ => sq_nonneg _)
  rw [oneFormJetL2_norm_sq hV, hμ]
  change (∫ q in S, ‖W q‖ ^ 2 + covariantEnergy V q ∂μ) ≤
    (∫ q in S, exteriorEnergy V q ∂μ) + (μ.restrict S).real univ * ‖d‖ ^ 2
  rw [integral_add hIW hIC]
  linarith [mul_le_mul_of_nonneg_right hn' hN]

set_option maxHeartbeats 2400000 in
/-- The exterior energy gives the H¹ estimate for any strong coexact jet limit
of the smooth scalar Poisson approximants. -/
theorem norm_sq_coexactJetLimit_le {V : LocalAmbient n → LocalAmbient n}
    (hn : 0 < n) (hV : ContDiff ℝ ∞ V) {A : ℕ → SmoothSphereTests n}
    (hA : Tendsto (fun j => roundLaplaceLinear n (A j)) atTop (𝓝 (roundDivergenceMap V hV)))
    {hW : ∀ j, ContDiff ℝ ∞ (fun q => V q - gradient (A j).val q)}
    {z : OneFormJetL2 n}
    (hLim : Tendsto (fun j => oneFormJetL2 (fun q => V q - gradient (A j).val q) (hW j))
      atTop (𝓝 z)) :
    ‖z‖ ^ 2 ≤ ∫ q, exteriorEnergy V q ∂sphereVolume n := by
  let W := fun j q => V q - gradient (A j).val q
  let d := fun j => roundDivergenceMap (W j) (hW j)
  have hDiv :
      Tendsto d atTop (𝓝 0) := by
    have hConst : Tendsto (fun _ : ℕ => roundDivergenceMap V hV) atTop
        (𝓝 (roundDivergenceMap V hV)) := tendsto_const_nhds
    have hT := hConst.sub hA
    rw [sub_self] at hT
    refine hT.congr fun j => ?_
    apply ContinuousMap.ext
    intro q
    have hq : ‖q.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using q.property
    change sphereDivergence (radialTangentField V) q.val - roundLaplacian (A j).val q.val =
      sphereDivergence (radialTangentField (W j)) q.val
    exact (divergence_radialTangentField_sub_gradient hV (A j).property hq).symm
  let m := (sphereVolume n).real Set.univ
  let E := ∫ q, exteriorEnergy V q ∂sphereVolume n
  have hT : Tendsto (fun j => ‖oneFormJetL2 (W j) (hW j)‖ ^ 2) atTop (𝓝 (‖z‖ ^ 2)) :=
    hLim.norm.pow 2
  have hT' : Tendsto (fun j => E + m * ‖d j‖ ^ 2) atTop (𝓝 E) := by
    simpa only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] using
      (tendsto_const_nhds.add ((hDiv.norm.pow 2).const_mul m) :
        Tendsto (fun j => E + m * ‖d j‖ ^ 2) atTop (𝓝 (E + m * ‖(0 : C(RoundSphere n, ℝ))‖ ^ 2)))
  refine le_of_tendsto_of_tendsto hT hT' (Eventually.of_forall fun j => ?_)
  have h := oneFormJetL2_norm_sq_le hn (hW j)
  have hE : (∫ q, exteriorEnergy (W j) q ∂sphereVolume n) = E := by
    rw [sphereVolume_eq_hausdorff_restrict]
    change (∫ q in sphere (0 : LocalAmbient n) 1, exteriorEnergy (W j) q ∂μHE[n + 1]) =
      ∫ q, exteriorEnergy V q ∂sphereVolume n
    rw [sphereVolume_eq_hausdorff_restrict]
    apply setIntegral_congr_fun isClosed_sphere.measurableSet
    intro q hq
    exact exteriorEnergy_sub_gradient hV (A j).property
      (by simpa only [mem_sphere, dist_zero_right] using hq)
  rwa [hE] at h

end

end YauGap.Hodge
