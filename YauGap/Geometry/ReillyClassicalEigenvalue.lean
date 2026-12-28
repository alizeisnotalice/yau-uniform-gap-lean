module

public import YauGap.Geometry.ReillyClassical
public import YauGap.Geometry.ReillyRegionSupport

@[expose] public section

open scoped ContDiff MeasureTheory Topology
open Filter Function MeasureTheory Metric Set

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Separation.Round n → Bool}

theorem sphereHessianSquared_nonneg {f : LocalAmbient n → ℝ} {q : LocalAmbient n}
    (hq : ‖q‖ = 1) (hf : ContDiffAt ℝ 2 f q) (hE : ∀ᶠ y in 𝓝 q, fderiv ℝ f y y = 0) :
    0 ≤ sphereHessianSquared f q := by
  obtain ⟨e, he⟩ := exists_position_orthonormalFrame hq
  rw [sphereHessianSquared_eq_frame hf he hE]
  unfold frameHessianSquared
  positivity

theorem classical_twoSided_energy_pos
    (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c)
    {f : Bool → LocalAmbient n → ℝ} {a : LocalAmbient n → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hNonzero : ∃ q ∈ M, a q ≠ 0)
    (hEigen : Green.IsLaplacian M a (fun q => -lam * a q))
    (hf : ∀ s q, q ∈ closure (Separation.region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (hTrace : EqOn (f false) a M) :
    0 < ∫ q in sphere 0 1 \ M,
      glueSphereRegions M c (fun s y => ‖gradient (f s) y‖ ^ 2) q ∂μHE[n + 1] := by
  let D := Separation.region M c false
  let Ω := sphere (0 : LocalAmbient n) 1 \ M
  let μ : Measure (LocalAmbient n) := μHE[n + 1]
  let energyFun := glueSphereRegions M c (fun s y => ‖gradient (f s) y‖ ^ 2)
  have hgrad (s : Bool) : ContinuousOn (gradient (f s)) (closure (Separation.region M c s)) :=
    fun q hq => (contDiffAt_sphereGradient_of_contDiffAt (hf s q hq)).continuousAt.continuousWithinAt
  have hInt : IntegrableOn energyFun Ω μ :=
    integrableOn_glueSphereRegions hM hc (fun s => (hgrad s).norm.pow 2)
  have hNonneg : ∀ q ∈ Ω, 0 ≤ energyFun q := by
    intro q hq
    have hq' : q ∈ Separation.region M c false ∪ Separation.region M c true := by
      rwa [Separation.region_union]
    change 0 ≤ glueSphereRegions M c (fun s y => ‖gradient (f s) y‖ ^ 2) q
    rcases hq' with h | h
    · rw [eqOn_glueSphereRegions (fun s y => ‖gradient (f s) y‖ ^ 2) false h]
      exact sq_nonneg _
    · rw [eqOn_glueSphereRegions (fun s y => ‖gradient (f s) y‖ ^ 2) true h]
      exact sq_nonneg _
  have hΩ : MeasurableSet Ω := isClosed_sphere.measurableSet.diff hM.1.measurableSet
  apply lt_of_le_of_ne (setIntegral_nonneg hΩ hNonneg)
  intro hZero
  have hAE := (setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_mem hΩ).mono fun q hq => hNonneg q hq) hInt).mp hZero.symm
  have hDS : D ⊆ Ω := Separation.region_subset M c false
  have hDAE := hAE.filter_mono (ae_mono (Measure.restrict_mono hDS le_rfl))
  have hGradAE : gradient (f false) =ᵐ[μ.restrict D] 0 := by
    filter_upwards [hDAE, ae_restrict_mem (hc.region_measurable hM false)] with q hq hy
    have hh : ‖gradient (f false) q‖ ^ 2 = 0 :=
      (eqOn_glueSphereRegions (fun s y => ‖gradient (f s) y‖ ^ 2) false hy).symm.trans hq
    exact norm_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hh)
  have hGradZero := eq_zero_on_sphereRegion_of_ae_eq_zero hM hc false
    (fun q hq => (contDiffAt_sphereGradient_of_contDiffAt (hf false q (subset_closure hq))).continuousAt)
    hGradAE
  have hMCl : M ⊆ closure D := by rw [hc.region_closure hM false]; exact subset_union_right
  have hGradM (q : LocalAmbient n) (hq : q ∈ M) : gradient (f false) q = 0 := by
    have hMap : MapsTo (gradient (f false)) D {0} := fun q hq => hGradZero hq
    have h := (hMap.closure_of_continuousOn (hgrad false)) (hMCl hq)
    simpa only [closure_singleton, mem_singleton_iff] using h
  obtain ⟨q, hq, hqa⟩ := hNonzero
  obtain ⟨U, X, hPatch, x, hx, rfl⟩ := hM.2.2.2.1 q hq
  have hU : ∀ᶠ y in 𝓝 x, y ∈ U := hPatch.1.mem_nhds hx
  have hDeriv : fderiv ℝ (a ∘ X) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hU, hU.eventually_nhds] with y hy hy'
    have hz : X y ∈ M := Area.patch_image_subset hPatch Subset.rfl ⟨y, hy, rfl⟩
    have he : a ∘ X =ᶠ[𝓝 y] f false ∘ X := hy'.mono fun z hz =>
      (hTrace (Area.patch_image_subset hPatch Subset.rfl ⟨z, hz, rfl⟩)).symm
    have hFD : fderiv ℝ (f false) (X y) = 0 := by
      ext v
      rw [← inner_gradient_left, hGradM _ hz, inner_zero_left]
      rfl
    have hXd := (hPatch.2.1.contDiffAt (hPatch.1.mem_nhds hy)).differentiableAt (by simp)
    rw [he.fderiv_eq (𝕜 := ℝ), fderiv_comp y ((hf false _ (hMCl hz)).differentiableAt (by simp)) hXd,
      hFD, ContinuousLinearMap.zero_comp, Pi.zero_apply]
  have hSecond : fderiv ℝ (fderiv ℝ (a ∘ X)) x = 0 := by
    rw [hDeriv.fderiv_eq (𝕜 := ℝ)]
    exact (hasFDerivAt_const (𝕜 := ℝ) (0 : LocalModel n →L[ℝ] ℝ) x).fderiv
  have hLap : localLaplacian X (a ∘ X) x = 0 := by
    have hFirst : fderiv ℝ (a ∘ X) x = 0 := hDeriv.self_of_nhds
    simp [localLaplacian, localSecond, metricTrace, hSecond, hFirst]
  exact (mul_ne_zero (neg_ne_zero.mpr hlam.ne') hqa) ((hEigen U X hPatch x hx).symm.trans hLap)

/-- For an eigenfunction trace, two-sided Reilly relates the bulk Hessian integral
to the energy by the precise factor `2 * lam - n`. -/
theorem classical_twoSided_eigenfunction_identity
    (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c)
    {f : Bool → LocalAmbient n → ℝ} {a : LocalAmbient n → ℝ} {lam : ℝ}
    (ha : ContDiff ℝ ∞ a) (hEigen : Green.IsLaplacian M a (fun q => -lam * a q))
    (hf : ∀ s q, q ∈ closure (Separation.region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (hE : ∀ s q, q ∈ closure (Separation.region M c s) → ∀ᶠ y in 𝓝 q, fderiv ℝ (f s) y y = 0)
    (hHarmonic : ∀ s q, q ∈ Separation.region M c s → Laplacian.laplacian (f s) q = 0)
    (hTrace : ∀ s, EqOn (f s) a M) :
    (∫ q in sphere 0 1 \ M, glueSphereRegions M c (sphereHessianSquared ∘ f) q ∂μHE[n + 1]) =
      (2 * lam - n) * (∫ q in sphere 0 1 \ M,
        glueSphereRegions M c (fun s y => ‖gradient (f s) y‖ ^ 2) q ∂μHE[n + 1]) := by
  obtain ⟨b, hb, _, hEn, hReilly⟩ := classical_twoSided_reilly hM hc ha hf hE hHarmonic hTrace
  have hDir := Green.green_first hM ha ((contDiff_const.mul ha).continuous.continuousOn) hEigen hb
  have hDir' : dirichletForm M a b = lam * (∫ q in M, a q * b q ∂μHE[n]) := by
    change dirichletForm M a b = -(∫ q in M, b q * (-lam * a q) ∂μHE[n]) at hDir
    have he : (fun q => b q * (-lam * a q)) = fun q => (-lam) * (a q * b q) := by
      funext q
      ring
    rw [he, integral_const_mul, neg_mul, neg_neg] at hDir
    exact hDir
  rw [hReilly, hDir', hEn]
  ring

/-- With a classical harmonic extension of positive energy, Reilly gives the
Choi–Wang lower bound for a smooth positive eigenfunction. -/
theorem classical_twoSided_eigenvalue_ge_half
    (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c)
    {f : Bool → LocalAmbient n → ℝ} {a : LocalAmbient n → ℝ} {lam : ℝ}
    (ha : ContDiff ℝ ∞ a) (hEigen : Green.IsLaplacian M a (fun q => -lam * a q))
    (hf : ∀ s q, q ∈ closure (Separation.region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (hE : ∀ s q, q ∈ closure (Separation.region M c s) → ∀ᶠ y in 𝓝 q, fderiv ℝ (f s) y y = 0)
    (hHarmonic : ∀ s q, q ∈ Separation.region M c s → Laplacian.laplacian (f s) q = 0)
    (hTrace : ∀ s, EqOn (f s) a M)
    (hEnergy : 0 < ∫ q in sphere 0 1 \ M,
      glueSphereRegions M c (fun s y => ‖gradient (f s) y‖ ^ 2) q ∂μHE[n + 1]) :
    (n : ℝ) / 2 ≤ lam := by
  have hHess : 0 ≤ ∫ q in sphere 0 1 \ M,
      glueSphereRegions M c (sphereHessianSquared ∘ f) q ∂μHE[n + 1] := by
    apply setIntegral_nonneg (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
    intro q hq
    have hq' : q ∈ Separation.region M c false ∪ Separation.region M c true := by
      rwa [Separation.region_union]
    have hqS : ‖q‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hq.1
    have hSide (s : Bool) (hs : q ∈ Separation.region M c s) :
        0 ≤ glueSphereRegions M c (sphereHessianSquared ∘ f) q := by
      rw [eqOn_glueSphereRegions (sphereHessianSquared ∘ f) s hs]
      exact sphereHessianSquared_nonneg hqS ((hf s q (subset_closure hs)).of_le (by simp))
        (hE s q (subset_closure hs))
    exact hq'.elim (hSide false) (hSide true)
  rw [classical_twoSided_eigenfunction_identity hM hc ha hEigen hf hE hHarmonic hTrace] at hHess
  linarith [nonneg_of_mul_nonneg_left hHess hEnergy]

end

end YauGap.Geometry
