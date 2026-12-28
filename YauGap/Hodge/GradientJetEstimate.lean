module

public import YauGap.Hodge.OneFormJet

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

theorem sphereVolume_eq_hausdorff_restrict (n : ℕ) :
    sphereVolume n = (μHE[n + 1] : Measure (LocalAmbient n)).restrict (sphere 0 1) := by
  have he := map_roundVolume n
  rw [roundVolume, map_comap_subtypeVal isClosed_sphere.measurableSet] at he
  exact he.symm

theorem smooth_gradient_contDiff {f : LocalAmbient n → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gradient f) :=
  contDiff_iff_contDiffAt.mpr fun _ => contDiffAt_sphereGradient_of_contDiffAt hf.contDiffAt

theorem gradient_sub_smooth {f g : LocalAmbient n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    gradient (fun q => f q - g q) = fun q => gradient f q - gradient g q := by
  funext q
  have hF := ((hf.differentiable (by simp) q).hasFDerivAt.sub
    (hg.differentiable (by simp) q).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => f y - g y) q = _ at hF
  simp only [gradient, hF, map_sub]

/-- An exact gradient's H¹ jet is controlled by its scalar Laplace load. -/
theorem norm_oneFormJetL2_gradient_le (hn : 0 < n) (f : SmoothSphereTests n) :
    ‖oneFormJetL2 (gradient f.val) (smooth_gradient_contDiff f.property)‖ ≤
      Real.sqrt ((sphereVolume n).real univ) * ‖roundLaplaceLinear n f‖ := by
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
  have hBound : (∫ q in S, roundLaplacian f.val q ^ 2 ∂μ) ≤
      (sphereVolume n).real univ * ‖roundLaplaceLinear n f‖ ^ 2 := by
    have hMono : (∫ q in S, roundLaplacian f.val q ^ 2 ∂μ) ≤
        ∫ _ in S, ‖roundLaplaceLinear n f‖ ^ 2 ∂μ := by
      apply setIntegral_mono_on
        (integrableOn_unitSphere_of_continuousAt fun _ _ => (continuous_roundLaplacian f.property).continuousAt.pow 2)
        (integrableOn_const (C := (‖roundLaplaceLinear n f‖ ^ 2 : ℝ)) measure_unitSphere_ne_top)
        isClosed_sphere.measurableSet
      intro q hq
      have he : ‖roundLaplacian f.val q‖ ≤ ‖roundLaplaceLinear n f‖ :=
        (roundLaplaceLinear n f).norm_coe_le_norm ⟨q, hq⟩
      change roundLaplacian f.val q ^ 2 ≤ ‖roundLaplaceLinear n f‖ ^ 2
      rw [← sq_abs (roundLaplacian f.val q)]
      exact pow_le_pow_left₀ (abs_nonneg _) he _
    change _ ≤ ∫ _, ‖roundLaplaceLinear n f‖ ^ 2 ∂μ.restrict S at hMono
    rw [hμ]
    simpa only [integral_const, smul_eq_mul] using hMono
  rw [hμ] at hBound
  apply le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), oneFormJetL2_norm_sq hV, hμ]
  change (∫ q in S, ‖W q‖ ^ 2 + covariantEnergy V q ∂μ) ≤ _
  rw [integral_add hW hC]
  linarith [mul_le_mul_of_nonneg_right hn' hN0]

/-- The approximate coexact parts form an actual Cauchy sequence of H¹ jets
on the sphere. -/
theorem exists_cauchy_coexact_jets {V : LocalAmbient n → LocalAmbient n}
    (hn : 0 < n) (hV : ContDiff ℝ ∞ V) :
    ∃ A : ℕ → SmoothSphereTests n,
      ∃ hW : ∀ j, ContDiff ℝ ∞ (fun q => V q - gradient (A j).val q),
        Tendsto (fun j => roundLaplaceLinear n (A j)) atTop (𝓝 (roundDivergenceMap V hV)) ∧
        CauchySeq (fun j => oneFormJetL2 (fun q => V q - gradient (A j).val q) (hW j)) := by
  obtain ⟨A, hA⟩ := exists_laplace_approximants (roundDivergenceMap V hV)
    (roundAverage_roundDivergenceMap V hV)
  have hW (j : ℕ) := hV.sub (smooth_gradient_contDiff (A j).property)
  refine ⟨A, hW, hA, ?_⟩
  let m := Real.sqrt ((sphereVolume n).real univ)
  have hm : 0 < m := Real.sqrt_pos.mpr (sphereVolume_mass_pos n)
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hA.cauchySeq (ε / m) (div_pos hε hm)
  refine ⟨N, fun i hi j hj => ?_⟩
  have hB := norm_oneFormJetL2_gradient_le hn (A j - A i)
  have hEq : (fun q => (V q - gradient (A i).val q) - (V q - gradient (A j).val q)) =
      gradient (A j - A i).val := by
    change (fun q => _ - _) = gradient (fun q => (A j).val q - (A i).val q)
    rw [gradient_sub_smooth (A j).property (A i).property]
    funext q
    abel
  have hJ {F G : LocalAmbient n → LocalAmbient n} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
      (he : F = G) : oneFormJetL2 F hF = oneFormJetL2 G hG := by
    subst G
    rfl
  have hNorm :
      dist (oneFormJetL2 (fun q => V q - gradient (A i).val q) (hW i))
        (oneFormJetL2 (fun q => V q - gradient (A j).val q) (hW j)) =
        ‖oneFormJetL2 (gradient (A j - A i).val) (smooth_gradient_contDiff (A j - A i).property)‖ := by
    rw [dist_eq_norm, ← oneFormJetL2_sub, hJ _ _ hEq]
  rw [hNorm]
  apply lt_of_le_of_lt hB
  rw [map_sub, ← dist_eq_norm, mul_comm]
  exact (lt_div_iff₀ hm).mp (hN j hj i hi)

end

end YauGap.Hodge
