module

public import YauGap.Geometry.ReillyClassicalEigenvalue
public import YauGap.Geometry.ReillySphereHemisphere

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

/-- The Reilly field vanishes at a harmonic sphere point with zero tangent Hessian. -/
theorem canonicalSphereReillyField_eq_zero_of_hessianSquared_eq_zero
    {f : LocalAmbient n → ℝ} {q : LocalAmbient n} (hq : ‖q‖ = 1)
    (hf : ContDiffAt ℝ 2 f q) (hE : ∀ᶠ y in 𝓝 q, fderiv ℝ f y y = 0)
    (hL : Laplacian.laplacian f q = 0) (hH : sphereHessianSquared f q = 0) :
    canonicalSphereReillyField f q = 0 := by
  obtain ⟨e, he⟩ := exists_position_orthonormalFrame hq
  let eFull : Fin (n + 2) → LocalAmbient n := Fin.cons q e
  have hSpan := he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  let B := OrthonormalBasis.mk he hSpan.ge
  have hB : (B : Fin (n + 2) → LocalAmbient n) = eFull := OrthonormalBasis.coe_mk _ _
  have hB₀ : B 0 = q := by
    simp only [hB, eFull, Fin.cons_zero]
  have hBsucc (i : Fin (n + 1)) : B i.succ = e i := by
    simp only [hB, eFull, Fin.cons_succ]
  have hS : frameHessianSquared e f q = 0 := (sphereHessianSquared_eq_frame hf he hE).symm.trans hH
  simp only [frameHessianSquared, directionalDerivative_eq_second hf] at hS
  have hHess (i j : Fin (n + 1)) : fderiv ℝ (fderiv ℝ f) q (e i) (e j) = 0 := by
    have hs := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hS i (Finset.mem_univ _)
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hs j (Finset.mem_univ _)
    exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hh
  have hRad : ⟪q, gradient f q⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (inner_gradient_left.trans hE.self_of_nhds)
  have hAlong (i : Fin (n + 1)) : fderiv ℝ (fderiv ℝ f) q (gradient f q) (e i) = 0 := by
    let D := (ContinuousLinearMap.apply ℝ ℝ (e i)).comp (fderiv ℝ (fderiv ℝ f) q)
    have hrepr := B.sum_repr' (gradient f q)
    change D (gradient f q) = 0
    rw [← hrepr, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul]
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [hB₀, hRad, zero_smul]
    · rw [hBsucc]
      change _ • fderiv ℝ (fderiv ℝ f) q (e k) (e i) = _
      rw [hHess, smul_zero]
  have hT (i : Fin (n + 1)) : ⟪q, e i⟫_ℝ = 0 := by
    simpa only [Fin.cons_zero, Fin.cons_succ] using he.2 (Fin.succ_ne_zero i).symm
  have hInner (j : Fin (n + 2)) : ⟪canonicalSphereReillyField f q, B j⟫_ℝ = 0 := by
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [hB₀]
      exact (real_inner_comm _ _).trans (inner_canonicalSphereReillyField_position hq)
    · rw [hBsucc, ← sphereReillyField_eq_canonical_at B hf,
        inner_sphereReillyField_of_tangent B hf (hT i) hE.self_of_nhds,
        frameLaplacian_eq_laplacian_at B hf, hL,
        sphereProjectedGradient_eq_gradient_of_radialDerivative_eq_zero hE.self_of_nhds,
        hAlong, zero_mul, sub_zero]
  have hNorm : ‖canonicalSphereReillyField f q‖ ^ 2 = 0 := by
    rw [← B.sum_sq_inner_left, Finset.sum_eq_zero fun j _ => by rw [hInner]; norm_num]
  exact norm_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hNorm)

/-- The divergence of an ambient field vanishing on a relative sphere neighborhood is zero. -/
theorem sphereDivergence_eq_zero_of_eventually_eq_zero_on_unitSphere
    {W : LocalAmbient n → LocalAmbient n} {q : LocalAmbient n} (hq : ‖q‖ = 1)
    (hW : DifferentiableAt ℝ W q) (hZ : ∀ᶠ y in 𝓝 q, ‖y‖ = 1 → W y = 0) :
    sphereDivergence W q = 0 := by
  obtain ⟨X, hReg, hXq, hImg⟩ := exists_hemisphereGraph hq
  have h0 : (0 : LocalModel (n + 1)) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
  have hX := (hReg.2.1.contDiffAt (Metric.isOpen_ball.mem_nhds h0)).differentiableAt (by simp)
  have hNear : ∀ᶠ u in 𝓝 (0 : LocalModel (n + 1)), ‖X u‖ = 1 := by
    have hb : ∀ᶠ u in 𝓝 (0 : LocalModel (n + 1)), u ∈ Metric.ball 0 1 := Metric.isOpen_ball.mem_nhds h0
    filter_upwards [hb] with u hu
    have hh : X u ∈ X '' Metric.ball 0 1 := ⟨u, hu, rfl⟩
    rw [hImg] at hh
    exact hh.1
  have hW' : DifferentiableAt ℝ W (X 0) := hXq.symm ▸ hW
  have hT : Tendsto X (𝓝 0) (𝓝 q) := by
    have h := hX.continuousAt.tendsto
    rwa [hXq] at h
  have he : W ∘ X =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hNear, hT.eventually hZ] with u hu hv
    exact hv hu
  have hD : fderiv ℝ (W ∘ X) 0 = 0 :=
    (he.fderiv_eq (𝕜 := ℝ)).trans ((hasFDerivAt_const (𝕜 := ℝ) (0 : LocalAmbient n) 0).fderiv)
  rw [← hXq, ← chartDivergence_comp_ambientSphere hX hNear (hReg.2.2.1 _ h0) hW']
  simp [chartDivergence, hD, metricTrace]

/-- In positive hypersurface dimension a harmonic radial extension cannot have
zero tangent Hessian on a relative sphere neighborhood and a nonzero gradient there. -/
theorem gradient_eq_zero_of_eventually_hessianSquared_eq_zero
    (hn : 0 < n) {f : LocalAmbient n → ℝ} {q : LocalAmbient n} (hq : ‖q‖ = 1)
    (hf : ContDiffAt ℝ ∞ f q)
    (hE : ∀ᶠ y in 𝓝 q, ‖y‖ = 1 →
      Laplacian.laplacian f y = 0 ∧ sphereHessianSquared f y = 0 ∧
      (∀ᶠ z in 𝓝 y, fderiv ℝ f z z = 0)) : gradient f q = 0 := by
  have hf3 : ContDiffAt ℝ 3 f q := hf.of_le (by simp)
  have hField : ∀ᶠ y in 𝓝 q, ‖y‖ = 1 → canonicalSphereReillyField f y = 0 := by
    filter_upwards [hE, hf3.eventually (by decide)] with y hy hyf
    intro hyq
    exact canonicalSphereReillyField_eq_zero_of_hessianSquared_eq_zero hyq
        (hyf.of_le (by norm_num)) (hy hyq).2.2 (hy hyq).1 (hy hyq).2.1
  have hDiv := sphereDivergence_eq_zero_of_eventually_eq_zero_on_unitSphere hq
    ((contDiffAt_canonicalSphereReillyField hf).differentiableAt (by simp)) hField
  obtain ⟨hL, hH, hRad⟩ := hE.self_of_nhds hq
  rw [sphereDivergence_canonicalSphereReillyField hq hf3 hRad, hL, hH, zero_pow (by norm_num),
    zero_sub, neg_zero, zero_sub, neg_eq_zero] at hDiv
  exact norm_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp
    ((mul_eq_zero.mp hDiv).resolve_left (by exact_mod_cast hn.ne')))

/-- Positive energy for classical harmonic representatives forces positive total
regular Hessian energy on the two domains. -/
theorem classical_twoSided_hessian_integral_pos
    (hn : 0 < n) {M : Set (LocalAmbient n)} (hM : Hypersurface M)
    {c : Separation.Round n → Bool} (hc : Separation.GlobalSides (Separation.wall M) c)
    {f : Bool → LocalAmbient n → ℝ}
    (hf : ∀ s q, q ∈ closure (Separation.region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (hE : ∀ s q, q ∈ closure (Separation.region M c s) → ∀ᶠ y in 𝓝 q, fderiv ℝ (f s) y y = 0)
    (hHarmonic : ∀ s q, q ∈ Separation.region M c s → Laplacian.laplacian (f s) q = 0)
    (hEnergy : 0 < ∫ q in sphere 0 1 \ M,
      glueSphereRegions M c (fun s y => ‖gradient (f s) y‖ ^ 2) q ∂μHE[n + 1]) :
    0 < ∫ q in sphere 0 1 \ M, glueSphereRegions M c (sphereHessianSquared ∘ f) q ∂μHE[n + 1] := by
  let H := glueSphereRegions M c (sphereHessianSquared ∘ f)
  let Ω := sphere (0 : LocalAmbient n) 1 \ M
  let μ : Measure (LocalAmbient n) := μHE[n + 1]
  let T (s : Bool) (q : LocalAmbient n) :=
    -sphereDivergence (canonicalSphereReillyField (f s)) q - (n : ℝ) * ‖gradient (f s) q‖ ^ 2
  have hS (s : Bool) (q : LocalAmbient n) (hq : q ∈ Separation.region M c s) : ‖q‖ = 1 := by
    simpa only [Separation.Round, mem_sphere, dist_zero_right] using (Separation.region_subset M c s hq).1
  have hContT (s : Bool) (q : LocalAmbient n) (hq : q ∈ closure (Separation.region M c s)) :
      ContinuousAt (T s) q := by
    have hW := contDiffAt_canonicalSphereReillyField (hf s q hq)
    have hDiv := continuousAt_sphereDivergence_of_contDiffAt (hW.of_le (by simp))
    have hGrad := (contDiffAt_sphereGradient_of_contDiffAt (hf s q hq)).continuousAt
    exact hDiv.neg.sub (continuousAt_const.mul (hGrad.norm.pow 2))
  have hEqT (s : Bool) : EqOn (T s) (sphereHessianSquared (f s)) (Separation.region M c s) := by
    intro q hq
    change -sphereDivergence (canonicalSphereReillyField (f s)) q -
      (n : ℝ) * ‖gradient (f s) q‖ ^ 2 = _
    rw [sphereDivergence_canonicalSphereReillyField (hS s q hq) ((hf s q (subset_closure hq)).of_le (by simp))
      (hE s q (subset_closure hq)), hHarmonic s q hq, zero_pow (by norm_num)]
    ring
  have hEqGlue : EqOn (glueSphereRegions M c T) H Ω := by
    intro q hq
    have hq' : q ∈ Separation.region M c false ∪ Separation.region M c true := by
      rwa [Separation.region_union]
    have hOne (s : Bool) (hs : q ∈ Separation.region M c s) : glueSphereRegions M c T q = H q := by
      change glueSphereRegions M c T q = glueSphereRegions M c (sphereHessianSquared ∘ f) q
      rw [eqOn_glueSphereRegions T s hs, eqOn_glueSphereRegions (sphereHessianSquared ∘ f) s hs]
      exact hEqT s hs
    exact hq'.elim (hOne false) (hOne true)
  have hΩ : MeasurableSet Ω := isClosed_sphere.measurableSet.diff hM.1.measurableSet
  have hInt : IntegrableOn H Ω μ :=
    (integrableOn_glueSphereRegions hM hc (fun s q hq => (hContT s q hq).continuousWithinAt)).congr_fun hEqGlue hΩ
  have hNonneg (q : LocalAmbient n) (hq : q ∈ Ω) : 0 ≤ H q := by
    have hq' : q ∈ Separation.region M c false ∪ Separation.region M c true := by
      rwa [Separation.region_union]
    have hOne (s : Bool) (hs : q ∈ Separation.region M c s) : 0 ≤ H q := by
      change 0 ≤ glueSphereRegions M c (sphereHessianSquared ∘ f) q
      rw [eqOn_glueSphereRegions (sphereHessianSquared ∘ f) s hs]
      exact sphereHessianSquared_nonneg (hS s q hs) ((hf s q (subset_closure hs)).of_le (by simp))
        (hE s q (subset_closure hs))
    exact hq'.elim (hOne false) (hOne true)
  apply lt_of_le_of_ne (setIntegral_nonneg hΩ hNonneg)
  intro hZero
  have hAE := (setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_mem hΩ).mono fun q hq => hNonneg q hq) hInt).mp hZero.symm
  have hH₀ (s : Bool) : EqOn (sphereHessianSquared (f s)) 0 (Separation.region M c s) := by
    have hDAE := hAE.filter_mono (ae_mono (Measure.restrict_mono (Separation.region_subset M c s) le_rfl))
    have hT₀ : T s =ᵐ[μ.restrict (Separation.region M c s)] 0 := by
      filter_upwards [hDAE, ae_restrict_mem (hc.region_measurable hM s)] with q hq hqs
      exact (hEqT s hqs).trans ((eqOn_glueSphereRegions (sphereHessianSquared ∘ f) s hqs).symm.trans hq)
    have hSide := eq_zero_on_sphereRegion_of_ae_eq_zero hM hc s
      (fun q hq => hContT s q (subset_closure hq)) hT₀
    intro q hq
    exact (hEqT s hq).symm.trans (hSide hq)
  have hGrad₀ (s : Bool) (q : LocalAmbient n) (hq : q ∈ Separation.region M c s) : gradient (f s) q = 0 := by
    obtain ⟨O, hO, hEquiv⟩ := hc.region_open hM s
    have hqO : q ∈ O := (show q ∈ sphere 0 1 ∩ O from hEquiv ▸ hq).2
    apply gradient_eq_zero_of_eventually_hessianSquared_eq_zero hn (hS s q hq) (hf s q (subset_closure hq))
    have hNear : ∀ᶠ y in 𝓝 q, y ∈ O := hO.mem_nhds hqO
    filter_upwards [hNear] with y hyO
    intro hyS
    have hy : y ∈ Separation.region M c s := by
      rw [hEquiv]
      exact ⟨by simpa only [Separation.Round, mem_sphere, dist_zero_right] using hyS, hyO⟩
    exact ⟨hHarmonic s y hy, hH₀ s hy, hE s y (subset_closure hy)⟩
  apply hEnergy.ne'
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro q hq
  have hq' : q ∈ Separation.region M c false ∪ Separation.region M c true := by
    rwa [Separation.region_union]
  have hOne (s : Bool) (hs : q ∈ Separation.region M c s) :
      glueSphereRegions M c (fun s y => ‖gradient (f s) y‖ ^ 2) q = 0 := by
    rw [eqOn_glueSphereRegions (fun s y => ‖gradient (f s) y‖ ^ 2) s hs]
    change ‖gradient (f s) q‖ ^ 2 = 0
    rw [hGrad₀ s q hs, norm_zero]
    norm_num
  exact hq'.elim (hOne false) (hOne true)

/-- A smooth positive eigenfunction with a classical two-sided harmonic extension
satisfies the strict Choi–Wang inequality. -/
theorem classical_twoSided_eigenvalue_gt_half
    (hn : 0 < n) (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c)
    {f : Bool → LocalAmbient n → ℝ} {a : LocalAmbient n → ℝ} {lam : ℝ}
    (ha : ContDiff ℝ ∞ a) (hlam : 0 < lam) (hNonzero : ∃ q ∈ M, a q ≠ 0)
    (hEigen : Green.IsLaplacian M a (fun q => -lam * a q))
    (hf : ∀ s q, q ∈ closure (Separation.region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (hE : ∀ s q, q ∈ closure (Separation.region M c s) → ∀ᶠ y in 𝓝 q, fderiv ℝ (f s) y y = 0)
    (hHarmonic : ∀ s q, q ∈ Separation.region M c s → Laplacian.laplacian (f s) q = 0)
    (hTrace : ∀ s, EqOn (f s) a M) : (n : ℝ) / 2 < lam := by
  have hEnergy := classical_twoSided_energy_pos hM hc hlam hNonzero hEigen hf (hTrace false)
  have hHess := classical_twoSided_hessian_integral_pos hn hM hc hf hE hHarmonic hEnergy
  rw [classical_twoSided_eigenfunction_identity hM hc ha hEigen hf hE hHarmonic hTrace] at hHess
  linarith [pos_of_mul_pos_left hHess hEnergy.le]

end

end YauGap.Geometry
