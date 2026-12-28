module

public import YauGap.Geometry.ReillyRegionSupport
public import YauGap.Geometry.ReillyHarmonicField
public import YauGap.Geometry.ReillyClassical
public import YauGap.Geometry.ReillyRadialNormalization

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Separation.Round n → Bool}

/-- Smooth scalar tests supported in one spherical region determine a continuous
integrand there pointwise. -/
theorem eq_zero_on_sphereRegion_of_test_integrals
    (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c) (s : Bool)
    {T : LocalAmbient n → ℝ}
    (hT : ∀ q ∈ closure (Separation.region M c s), ContinuousAt T q)
    (hZero : ∀ g : LocalAmbient n → ℝ, ContDiff ℝ ∞ g →
      tsupport g ∩ sphere 0 1 ⊆ Separation.region M c s →
        (∫ y in Separation.region M c s, g y * T y ∂μHE[n + 1]) = 0) :
    EqOn T 0 (Separation.region M c s) := by
  let D := Separation.region M c s
  let S := sphere (0 : LocalAmbient n) 1
  obtain ⟨O, hO, hDO⟩ := hc.region_open hM s
  have hNoPos (T' : LocalAmbient n → ℝ)
      (hT' : ∀ q ∈ closure D, ContinuousAt T' q)
      (hZero' : ∀ g : LocalAmbient n → ℝ, ContDiff ℝ ∞ g → tsupport g ∩ S ⊆ D →
        (∫ y in D, g y * T' y ∂μHE[n + 1]) = 0) (q : LocalAmbient n) (hq : q ∈ D) : T' q ≤ 0 := by
    apply le_of_not_gt
    intro hPos
    have hqO : q ∈ O := (show q ∈ S ∩ O from hDO ▸ hq).2
    have hNear : {y | 0 < T' y} ∈ 𝓝 q :=
      (hT' q (subset_closure hq)).eventually_mem (Ioi_mem_nhds hPos)
    obtain ⟨r, hr, hBall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem (hO.mem_nhds hqO) hNear)
    let g : ContDiffBump q := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
    have hgSupp : tsupport g ⊆ O ∩ {y | 0 < T' y} := by
      rw [g.tsupport_eq]
      exact hBall
    have hSD : tsupport g ∩ S ⊆ D := by
      intro y hy
      change y ∈ Separation.region M c s
      rw [hDO]
      exact ⟨hy.2, (hgSupp hy.1).1⟩
    have hCont : ContinuousOn (fun y => g y * T' y) (closure D) :=
      fun y hy => (g.continuous.continuousAt.mul (hT' y hy)).continuousWithinAt
    have hInt := integrableOn_sphereRegion_of_continuousOn_closure hM hc s hCont
    have hMul : ∀ᵐ y ∂((μHE[n + 1] : Measure (LocalAmbient n)).restrict D), 0 ≤ g y * T' y := by
      apply Eventually.of_forall
      intro y
      by_cases hy : y ∈ tsupport g
      · exact mul_nonneg g.nonneg (hgSupp hy).2.le
      · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    have hAE := (setIntegral_eq_zero_iff_of_nonneg_ae hMul hInt).mp (hZero' g g.contDiff hSD)
    have hh := eq_zero_on_sphereRegion_of_ae_eq_zero hM hc s
      (B := fun y => g y * T' y) (fun y hy => g.continuous.continuousAt.mul (hT' y (subset_closure hy))) hAE hq
    have hgq : g q = 1 := g.eventuallyEq_one.self_of_nhds
    change g q * T' q = 0 at hh
    rw [hgq, one_mul] at hh
    exact hPos.ne' hh
  intro q hq
  have hPos := hNoPos T hT hZero q hq
  have hNeg := hNoPos (fun y => -T y) (fun y hy => (hT y hy).neg) (fun g hg hSupp => by
    simp_rw [mul_neg]
    rw [integral_neg, hZero g hg hSupp, neg_zero]) q hq
  change T q = 0
  linarith

/-- A weak harmonic representative that is smooth through a side's closure
satisfies the pointwise harmonic equation after radial normalization. -/
theorem sphereRegion_harmonic_of_weak
    (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c) (s : Bool)
    {f : LocalAmbient n → ℝ}
    (hf : ∀ q ∈ closure (Separation.region M c s), ContDiffAt ℝ ∞ f q)
    (hE : ∀ q ∈ Separation.region M c s, ∀ᶠ y in 𝓝 q, fderiv ℝ f y y = 0)
    (hWeak : ∀ g : LocalAmbient n → ℝ, ContDiff ℝ ∞ g → tsupport g ∩ sphere 0 1 ⊆ Separation.region M c s →
      (∫ q in Separation.region M c s, ⟪roundGradient f q, roundGradient g q⟫_ℝ ∂μHE[n + 1]) = 0) :
    EqOn (Laplacian.laplacian f) 0 (Separation.region M c s) := by
  let D := Separation.region M c s
  let S := sphere (0 : LocalAmbient n) 1
  let B (b : Bool) := if b = s then sphereProjectedGradient f else 0
  let T := sphereDivergence (sphereProjectedGradient f)
  have hBs : B s = sphereProjectedGradient f := ite_eq_left rfl
  have hBother : B (!s) = 0 := ite_eq_right (by cases s <;> decide)
  have hB (b : Bool) (q : LocalAmbient n) (hq : q ∈ closure (Separation.region M c b)) :
      ContDiffAt ℝ ∞ (B b) q := by
    by_cases hb : b = s
    · subst b
      rw [hBs]
      exact contDiffAt_sphereProjectedGradient_of_contDiffAt (hf q hq)
    · have h : B b = (0 : LocalAmbient n → LocalAmbient n) := ite_eq_right hb
      rw [h]
      exact contDiffAt_const
  have hTan (b : Bool) (q : LocalAmbient n) (hq : ‖q‖ = 1) : ⟪q, B b q⟫_ℝ = 0 := by
    by_cases hb : b = s
    · subst b
      rw [hBs]
      exact inner_sphereProjectedGradient_position hq
    · have h : B b = (0 : LocalAmbient n → LocalAmbient n) := ite_eq_right hb
      simp [h]
  have hT (q : LocalAmbient n) (hq : q ∈ closure D) : ContinuousAt T q :=
    continuousAt_sphereDivergence_of_contDiffAt ((contDiffAt_sphereProjectedGradient_of_contDiffAt
      (hf q hq)).of_le (by simp))
  have hTzero : EqOn T 0 D := by
    refine eq_zero_on_sphereRegion_of_test_integrals hM hc s hT ?_
    intro g hg hs
    let I := sphereDivergenceTest (glueSphereRegions M c B)
      (glueSphereRegions M c (sphereDivergence ∘ B)) g
    have hStokes := integral_sphereRegions_stokes hM hc hB hTan hg
    have hRHS : (∫ q in M, g q * sphereRegionJump M c B q ∂μHE[n]) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro q hq
      have hqS : q ∈ S := by simpa only [S, mem_sphere, dist_zero_right] using hM.2.2.1 q hq
      have hgq : g q = 0 := image_eq_zero_of_notMem_tsupport (fun h =>
        (Separation.region_subset M c s (hs ⟨h, hqS⟩)).2 hq)
      rw [hgq, zero_mul]
    rw [hRHS] at hStokes
    have hInt : (∫ q in S \ M, I q ∂μHE[n + 1]) = ∫ q in D, I q ∂μHE[n + 1] := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
        (Separation.region_subset M c s)
      rintro q ⟨hq, hqD⟩
      have hq' : q ∈ Separation.region M c false ∪ Separation.region M c true := by
        rwa [Separation.region_union]
      have hqOther : q ∈ Separation.region M c (!s) := by
        cases s
        · exact hq'.resolve_left hqD
        · exact hq'.resolve_right hqD
      change sphereDivergenceTest (glueSphereRegions M c B)
        (glueSphereRegions M c (sphereDivergence ∘ B)) g q = 0
      rw [sphereDivergenceTest, eqOn_glueSphereRegions B (!s) hqOther,
        eqOn_glueSphereRegions (sphereDivergence ∘ B) (!s) hqOther]
      change g q * sphereDivergence (B (!s)) q + fderiv ℝ g q (B (!s) q) = 0
      rw [hBother]
      simp [sphereDivergence]
    have hEq : EqOn I (fun q => g q * T q + ⟪roundGradient f q, roundGradient g q⟫_ℝ) D := by
      intro q hq
      have hqS : ‖q‖ = 1 := by simpa only [Separation.Round, mem_sphere, dist_zero_right] using
        (Separation.region_subset M c s hq).1
      change sphereDivergenceTest (glueSphereRegions M c B)
        (glueSphereRegions M c (sphereDivergence ∘ B)) g q =
          g q * T q + ⟪roundGradient f q, roundGradient g q⟫_ℝ
      rw [sphereDivergenceTest, eqOn_glueSphereRegions B s hq,
        eqOn_glueSphereRegions (sphereDivergence ∘ B) s hq]
      change g q * sphereDivergence (B s) q + fderiv ℝ g q (B s q) = _
      rw [hBs]
      have hPair' := inner_roundGradient_of_tangent g (inner_sphereProjectedGradient_position (f := f) hqS)
      change ⟪roundGradient g q, roundGradient f q⟫_ℝ = fderiv ℝ g q (roundGradient f q) at hPair'
      change g q * T q + fderiv ℝ g q (roundGradient f q) =
        g q * T q + ⟪roundGradient f q, roundGradient g q⟫_ℝ
      rw [← hPair', real_inner_comm (roundGradient g q)]
    have hG : IntegrableOn (fun q => g q * T q) D μHE[n + 1] :=
      integrableOn_sphereRegion_of_continuousOn_closure hM hc s
        (fun q hq => (hg.continuous.continuousAt.mul (hT q hq)).continuousWithinAt)
    have hPair : IntegrableOn (fun q => ⟪roundGradient f q, roundGradient g q⟫_ℝ) D μHE[n + 1] :=
      integrableOn_sphereRegion_of_continuousOn_closure hM hc s (fun q hq =>
        ((contDiffAt_sphereProjectedGradient_of_contDiffAt (hf q hq)).continuousAt.inner
          (contDiffAt_sphereProjectedGradient_of_contDiffAt hg.contDiffAt).continuousAt).continuousWithinAt)
    have hStokes' : (∫ q in S \ M, I q ∂μHE[n + 1]) = 0 := hStokes
    rw [hInt, setIntegral_congr_fun (hc.region_measurable hM s) hEq,
      integral_add hG hPair, hWeak g hg hs, add_zero] at hStokes'
    exact hStokes'
  intro q hq
  have hqS : ‖q‖ = 1 := by simpa only [Separation.Round, mem_sphere, dist_zero_right] using
    (Separation.region_subset M c s hq).1
  change Laplacian.laplacian f q = 0
  rw [← sphereDivergence_sphereProjectedGradient_of_radial hqS ((hf q (subset_closure hq)).of_le (by simp))
    (hE q hq)]
  exact hTzero hq

/-- The radial extension of a smooth weak harmonic representative has zero
ambient Laplacian on its spherical region. -/
theorem radialExtension_harmonic_of_weak
    (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c)
    {f : Bool → LocalAmbient n → ℝ}
    (hf : ∀ s q, q ∈ closure (Separation.region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (hWeak : ∀ s (g : LocalAmbient n → ℝ), ContDiff ℝ ∞ g →
      tsupport g ∩ sphere 0 1 ⊆ Separation.region M c s →
      (∫ q in Separation.region M c s, ⟪roundGradient (f s) q, roundGradient g q⟫_ℝ ∂μHE[n + 1]) = 0) :
    ∀ s q, q ∈ Separation.region M c s → Laplacian.laplacian (radialExtension (f s)) q = 0 := by
  intro s q hq
  have hS : closure (Separation.region M c s) ⊆ sphere (0 : LocalAmbient n) 1 :=
    closure_minimal ((Separation.region_subset M c s).trans sdiff_subset) isClosed_sphere
  have hSmooth (y : LocalAmbient n) (hy : y ∈ closure (Separation.region M c s)) :
      ContDiffAt ℝ ∞ (radialExtension (f s)) y := by
    have hUnit : ‖y‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hS hy
    have hy0 : y ≠ 0 := by
      intro h
      simp [h] at hUnit
    refine contDiffAt_radialExtension hy0 ?_
    rw [radialRetraction_eq_self_of_norm_eq_one hUnit]
    exact hf s y hy
  refine sphereRegion_harmonic_of_weak hM hc s hSmooth
    (fun y _ => Eventually.of_forall fun z => fderiv_radialExtension_self (f s) z) ?_ hq
  intro g hg hs
  rw [← hWeak s g hg hs]
  apply setIntegral_congr_fun (hc.region_measurable hM s)
  intro y hy
  have hUnit : ‖y‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hS (subset_closure hy)
  change ⟪sphereProjectedGradient (radialExtension (f s)) y, roundGradient g y⟫_ℝ = _
  rw [sphereProjectedGradient_eq_gradient_of_radialDerivative_eq_zero (fderiv_radialExtension_self (f s) y),
    gradient_radialExtension_eq_sphereProjectedGradient hUnit ((hf s y (subset_closure hy)).differentiableAt (by simp))]
  rfl

/-- Weak harmonicity suffices for the two-sided Reilly identity once the side
solutions have smooth representatives through their respective closures. -/
theorem classical_twoSided_reilly_of_smooth_weak
    (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c)
    {f : Bool → LocalAmbient n → ℝ} {a : LocalAmbient n → ℝ} (ha : ContDiff ℝ ∞ a)
    (hf : ∀ s q, q ∈ closure (Separation.region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (hWeak : ∀ s (g : LocalAmbient n → ℝ), ContDiff ℝ ∞ g →
      tsupport g ∩ sphere 0 1 ⊆ Separation.region M c s →
      (∫ q in Separation.region M c s, ⟪roundGradient (f s) q, roundGradient g q⟫_ℝ ∂μHE[n + 1]) = 0)
    (hTrace : ∀ s, EqOn (f s) a M) :
    let rad (s : Bool) := radialExtension (f s)
    ∃ b : LocalAmbient n → ℝ, ContDiff ℝ ∞ b ∧ EqOn b (sphereTraceCharge M c rad) M ∧
      (∫ q in sphere 0 1 \ M,
        glueSphereRegions M c (fun s y => ‖gradient (rad s) y‖ ^ 2) q ∂μHE[n + 1]) =
        ∫ q in M, a q * b q ∂μHE[n] ∧
      (∫ q in sphere 0 1 \ M,
        glueSphereRegions M c (sphereHessianSquared ∘ rad) q ∂μHE[n + 1]) =
        2 * dirichletForm M a b - (n : ℝ) * (∫ q in M, a q * b q ∂μHE[n]) := by
  apply classical_twoSided_reilly_radialExtension hM hc ha hf _ hTrace
  exact radialExtension_harmonic_of_weak hM hc hf hWeak

end

end YauGap.Geometry
