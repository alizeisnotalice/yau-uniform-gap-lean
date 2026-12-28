module

public import YauGap.Geometry.ReillyRegionStokes
public import YauGap.Geometry.ReillyHarmonicField
public import YauGap.Geometry.ReillyIntrinsicBoundary
public import YauGap.Geometry.ReillyRadialExtension
public import YauGap.Green.Ambient

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Separation.Round n → Bool}

/-- An embedded compact hypersurface has zero measure for the sphere volume. -/
theorem hypersurface_hausdorffVolume_zero (hM : Hypersurface M) :
    (μHE[n + 1] : Measure (LocalAmbient n)) M = 0 := by
  let _ : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hFin : (μHE[n] : Measure (LocalAmbient n)) M ≠ ⊤ := by
    simpa [surfaceMeasure] using (measure_ne_top (surfaceMeasure M) univ)
  exact (Measure.euclideanHausdorffMeasure_zero_or_top (Nat.lt_succ_self n) M).resolve_right hFin

theorem restrict_sphere_sdiff_hypersurface (hM : Hypersurface M) :
    (μHE[n + 1] : Measure (LocalAmbient n)).restrict (sphere 0 1 \ M) =
      (μHE[n + 1] : Measure (LocalAmbient n)).restrict (sphere 0 1) := by
  apply Measure.restrict_congr_set
  have hOut : ∀ᵐ y ∂(μHE[n + 1] : Measure (LocalAmbient n)), y ∉ M := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using hypersurface_hausdorffVolume_zero hM
  filter_upwards [hOut] with y hy
  simp [hy]

/-- The sum of the outward normal derivatives from the two complementary regions. -/
def sphereTraceCharge (M : Set (LocalAmbient n)) (c : Separation.Round n → Bool)
    (f : Bool → LocalAmbient n → ℝ) (q : LocalAmbient n) : ℝ :=
  fderiv ℝ (f false) q (outwardSphereNormal M c q) +
    fderiv ℝ (f true) q (-outwardSphereNormal M c q)

theorem sphereTraceCharge_smoothAlong
    (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c)
    {f : Bool → LocalAmbient n → ℝ}
    (hf : ∀ s q, q ∈ closure (Separation.region M c s) → ContDiffAt ℝ ∞ (f s) q) :
    Green.SmoothAlong M (sphereTraceCharge M c f) := by
  intro U X hPatch x hx
  have hU : ∀ᶠ y in 𝓝 x, y ∈ U := hPatch.1.mem_nhds hx
  have hXM (y : LocalModel n) (hy : y ∈ U) : X y ∈ M :=
    Area.patch_image_subset hPatch Subset.rfl ⟨y, hy, rfl⟩
  have hX := hPatch.2.1.contDiffAt (hPatch.1.mem_nhds hx)
  obtain ⟨N, hN, hNe⟩ := exists_ambient_outwardSphereNormal hM hc (hXM x hx)
  have hInside (s : Bool) : X x ∈ closure (Separation.region M c s) := by
    rw [hc.region_closure hM s]
    exact Or.inr (hXM x hx)
  let b (q : LocalAmbient n) := fderiv ℝ (f false) q (N q) + fderiv ℝ (f true) q (-N q)
  have hb : ContDiffAt ℝ ∞ b (X x) :=
    (((hf false _ (hInside false)).fderiv_right (by simp)).clm_apply hN).add
      (((hf true _ (hInside true)).fderiv_right (by simp)).clm_apply hN.neg)
  have hEq : sphereTraceCharge M c f ∘ X =ᶠ[𝓝 x] b ∘ X := by
    filter_upwards [hU, hX.continuousAt.tendsto.eventually hNe] with y hy he
    change sphereTraceCharge M c f (X y) = b (X y)
    rw [sphereTraceCharge, he (hXM y hy)]
  exact ((hb.comp x hX).congr_of_eventuallyEq hEq).contDiffWithinAt

private theorem sphereDivergenceTest_one (W : LocalAmbient n → LocalAmbient n) (D : LocalAmbient n → ℝ) :
    sphereDivergenceTest W D (fun _ => 1) = D := by
  funext q
  have hD := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) q).fderiv
  change fderiv ℝ (fun _ : LocalAmbient n => (1 : ℝ)) q = 0 at hD
  simp [sphereDivergenceTest, hD]

/-- The outward flux sum of `f ∇_S f` on the two sides is the trace times the normal charge. -/
theorem sphereRegionJump_greenField_eq {f : Bool → LocalAmbient n → ℝ} {a : LocalAmbient n → ℝ}
    (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c)
    (ha : ∀ s, EqOn (f s) a M) :
    EqOn (sphereRegionJump M c (sphereGreenField ∘ f))
      (fun q => a q * sphereTraceCharge M c f q) M := by
  intro q hq
  have hN := (outwardSphereNormal_spec hM hc hq).2.2.1
  have hOrth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hN
  change ⟪sphereGreenField (f false) q - sphereGreenField (f true) q,
    outwardSphereNormal M c q⟫_ℝ = _
  rw [inner_sub_left, sphereGreenField, sphereGreenField, real_inner_smul_left, real_inner_smul_left]
  change f false q * ⟪roundGradient (f false) q, _⟫_ℝ -
    f true q * ⟪roundGradient (f true) q, _⟫_ℝ = _
  rw [inner_roundGradient_of_tangent _ hOrth, inner_roundGradient_of_tangent _ hOrth,
    ha false hq, ha true hq]
  change _ = a q * sphereTraceCharge M c f q
  rw [sphereTraceCharge, map_neg]
  ring

/-- The actual conormal jump in the Reilly field written entirely with intrinsic
boundary quantities and the normal charge. -/
theorem sphereRegionJump_reillyField_eq
    (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c)
    {f : Bool → LocalAmbient n → ℝ} {a b L : LocalAmbient n → ℝ}
    (hf : ∀ s q, q ∈ closure (Separation.region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (hE : ∀ s q, q ∈ closure (Separation.region M c s) → ∀ᶠ y in 𝓝 q, fderiv ℝ (f s) y y = 0)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hTrace : ∀ s, EqOn (f s) a M) (hCharge : EqOn b (sphereTraceCharge M c f) M)
    (hL : Green.IsLaplacian M a L) :
    EqOn (sphereRegionJump M c (canonicalSphereReillyField ∘ f))
      (fun q => L q * b q - ⟪surfaceGradient M a q, surfaceGradient M b q⟫_ℝ) M := by
  intro q hq
  obtain ⟨U, X, hPatch, x, hx, rfl⟩ := hM.2.2.2.1 q hq
  have hU : ∀ᶠ y in 𝓝 x, y ∈ U := hPatch.1.mem_nhds hx
  have hXM (y : LocalModel n) (hy : y ∈ U) : X y ∈ M :=
    Area.patch_image_subset hPatch Subset.rfl ⟨y, hy, rfl⟩
  have hX := hPatch.2.1.contDiffAt (hPatch.1.mem_nhds hx)
  obtain ⟨N, hN, hNe⟩ := exists_ambient_outwardSphereNormal hM hc (hXM x hx)
  let ν := N ∘ X
  have he : ∀ᶠ y in 𝓝 x, outwardSphereNormal M c (X y) = ν y := by
    filter_upwards [hU, hX.continuousAt.tendsto.eventually hNe] with y hy h
    exact h (hXM y hy)
  have hν : IsLocalUnitNormal X ν x := by
    refine ⟨(hN.comp x hX).differentiableAt (by simp), ?_⟩
    filter_upwards [hU, he] with y hy hy'
    have hn := outwardSphereNormal_spec hM hc (hXM y hy)
    rw [hy'] at hn
    exact ⟨hn.1, (normalComponents_at_chart hPatch hy _).mp ⟨hn.2.1, hn.2.2.1⟩⟩
  have hCharge' : normalDerivative X ν (f false) + normalDerivative X (-ν) (f true) =ᶠ[𝓝 x] b ∘ X := by
    filter_upwards [hU, he] with y hy hy'
    have h := hCharge (hXM y hy)
    rw [sphereTraceCharge, hy'] at h
    exact h.symm
  have hTrace' (s : Bool) : f s ∘ X =ᶠ[𝓝 x] a ∘ X := hU.mono fun y hy => hTrace s (hXM y hy)
  have hInside (s : Bool) : X x ∈ closure (Separation.region M c s) := by
    rw [hc.region_closure hM s]
    exact Or.inr (hXM x hx)
  change ⟪canonicalSphereReillyField (f false) (X x) - canonicalSphereReillyField (f true) (X x),
    outwardSphereNormal M c (X x)⟫_ℝ = _
  rw [he.self_of_nhds, inner_sub_left, sub_eq_add_neg, ← inner_neg_right]
  exact sphereReillyFields_flux_eq_intrinsic hM hPatch hx hν ((hf false _ (hInside false)).of_le (by simp))
    ((hf true _ (hInside true)).of_le (by simp)) (hE false _ (hInside false)) (hE true _ (hInside true))
    (ha.differentiable (by simp) _) (hb.differentiable (by simp) _) (hTrace' false) (hTrace' true) hCharge' hL

/-- The weak Green identity for the gradients of the two harmonic representatives,
with their normal charge against the induced hypersurface area. -/
theorem classical_twoSided_charge
    (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c)
    {f : Bool → LocalAmbient n → ℝ}
    (hf : ∀ s q, q ∈ closure (Separation.region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (hE : ∀ s q, q ∈ closure (Separation.region M c s) → ∀ᶠ y in 𝓝 q, fderiv ℝ (f s) y y = 0)
    (hHarmonic : ∀ s q, q ∈ Separation.region M c s → Laplacian.laplacian (f s) q = 0)
    {g : LocalAmbient n → ℝ} (hg : ContDiff ℝ ∞ g) :
    (∫ q in sphere 0 1 \ M, ⟪gradient g q, glueSphereRegions M c (gradient ∘ f) q⟫_ℝ
      ∂μHE[n + 1]) = ∫ q in M, g q * sphereTraceCharge M c f q ∂μHE[n] := by
  let B := sphereProjectedGradient ∘ f
  have hB (s : Bool) (q : LocalAmbient n) (hq : q ∈ closure (Separation.region M c s)) :
      ContDiffAt ℝ ∞ (B s) q := contDiffAt_sphereProjectedGradient_of_contDiffAt (hf s q hq)
  have hStokes := integral_sphereRegions_stokes hM hc hB
    (fun _ _ hq => inner_sphereProjectedGradient_position hq) hg
  have hJump : EqOn (sphereRegionJump M c B) (sphereTraceCharge M c f) M := by
    intro q hq
    have hOrth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (outwardSphereNormal_spec hM hc hq).2.2.1
    change ⟪roundGradient (f false) q - roundGradient (f true) q, outwardSphereNormal M c q⟫_ℝ = _
    rw [inner_sub_left, inner_roundGradient_of_tangent _ hOrth, inner_roundGradient_of_tangent _ hOrth,
      sphereTraceCharge, map_neg, sub_eq_add_neg]
  have hSide (s : Bool) : EqOn (sphereDivergenceTest (glueSphereRegions M c B)
      (glueSphereRegions M c (sphereDivergence ∘ B)) g)
      (fun q => ⟪gradient g q, glueSphereRegions M c (gradient ∘ f) q⟫_ℝ)
      (Separation.region M c s) := by
    intro q hq
    have hqS : ‖q‖ = 1 := by
      simpa only [Separation.Round, mem_sphere, dist_zero_right] using (Separation.region_subset M c s hq).1
    have hRad := hE s q (subset_closure hq)
    change sphereDivergenceTest (glueSphereRegions M c B)
      (glueSphereRegions M c (sphereDivergence ∘ B)) g q =
        ⟪gradient g q, glueSphereRegions M c (gradient ∘ f) q⟫_ℝ
    rw [sphereDivergenceTest, eqOn_glueSphereRegions B s hq,
      eqOn_glueSphereRegions (sphereDivergence ∘ B) s hq, eqOn_glueSphereRegions (gradient ∘ f) s hq]
    change g q * sphereDivergence (sphereProjectedGradient (f s)) q +
      fderiv ℝ g q (sphereProjectedGradient (f s) q) = ⟪gradient g q, gradient (f s) q⟫_ℝ
    rw [sphereDivergence_sphereProjectedGradient_of_radial hqS ((hf s q (subset_closure hq)).of_le (by simp))
      hRad, hHarmonic s q hq, mul_zero, zero_add,
      sphereProjectedGradient_eq_gradient_of_radialDerivative_eq_zero hRad.self_of_nhds,
      inner_gradient_left]
  have hBulk : EqOn (sphereDivergenceTest (glueSphereRegions M c B)
      (glueSphereRegions M c (sphereDivergence ∘ B)) g)
      (fun q => ⟪gradient g q, glueSphereRegions M c (gradient ∘ f) q⟫_ℝ) (sphere 0 1 \ M) := by
    rw [← Separation.region_union M c]
    exact (hSide false).union (hSide true)
  rw [setIntegral_congr_fun (isClosed_sphere.measurableSet.diff hM.1.measurableSet) hBulk,
    setIntegral_congr_fun hM.1.measurableSet (fun q hq => by rw [hJump hq])] at hStokes
  exact hStokes

/-- Two-sided Reilly and Green energy identities for classical harmonic representatives.
The regular Hessian is integrated over the actual two complementary sphere domains. -/
theorem classical_twoSided_reilly
    (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c)
    {f : Bool → LocalAmbient n → ℝ} {a : LocalAmbient n → ℝ} (ha : ContDiff ℝ ∞ a)
    (hf : ∀ s q, q ∈ closure (Separation.region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (hE : ∀ s q, q ∈ closure (Separation.region M c s) → ∀ᶠ y in 𝓝 q, fderiv ℝ (f s) y y = 0)
    (hHarmonic : ∀ s q, q ∈ Separation.region M c s → Laplacian.laplacian (f s) q = 0)
    (hTrace : ∀ s, EqOn (f s) a M) :
    ∃ b : LocalAmbient n → ℝ, ContDiff ℝ ∞ b ∧ EqOn b (sphereTraceCharge M c f) M ∧
      (∫ q in sphere 0 1 \ M,
        glueSphereRegions M c (fun s y => ‖gradient (f s) y‖ ^ 2) q ∂μHE[n + 1]) =
        ∫ q in M, a q * b q ∂μHE[n] ∧
      (∫ q in sphere 0 1 \ M,
        glueSphereRegions M c (sphereHessianSquared ∘ f) q ∂μHE[n + 1]) =
        2 * dirichletForm M a b - (n : ℝ) * (∫ q in M, a q * b q ∂μHE[n]) := by
  obtain ⟨b, hb, hCharge⟩ := Green.exists_extension hM (sphereTraceCharge_smoothAlong hM hc hf)
  obtain ⟨L, hL, hΔ⟩ := Green.exists_smooth_laplacian hM ha
  refine ⟨b, hb, hCharge, ?_⟩
  let BEn := sphereGreenField ∘ f
  let energyFun := glueSphereRegions M c (fun s y => ‖gradient (f s) y‖ ^ 2)
  let WEn := glueSphereRegions M c (sphereDivergence ∘ BEn)
  let Ω := sphere (0 : LocalAmbient n) 1 \ M
  have hΩ : MeasurableSet Ω := isClosed_sphere.measurableSet.diff hM.1.measurableSet
  have hEnSide (s : Bool) : EqOn WEn energyFun (Separation.region M c s) := by
    intro q hq
    change glueSphereRegions M c (sphereDivergence ∘ BEn) q =
      glueSphereRegions M c (fun s y => ‖gradient (f s) y‖ ^ 2) q
    rw [eqOn_glueSphereRegions (sphereDivergence ∘ BEn) s hq,
      eqOn_glueSphereRegions (fun s y => ‖gradient (f s) y‖ ^ 2) s hq]
    have hqS : ‖q‖ = 1 := by
      simpa only [Separation.Round, mem_sphere, dist_zero_right] using
        (Separation.region_subset M c s hq).1
    change sphereDivergence (sphereGreenField (f s)) q = _
    rw [sphereDivergence_sphereGreenField hqS (hf s q (subset_closure hq)) (hE s q (subset_closure hq)),
      hHarmonic s q hq, mul_zero, zero_add]
  have hEn : EqOn WEn energyFun Ω := by
    change EqOn WEn energyFun (Separation.Round n \ M)
    rw [← Separation.region_union M c]
    exact (hEnSide false).union (hEnSide true)
  have hSmoothEn (s : Bool) (q : LocalAmbient n) (hq : q ∈ closure (Separation.region M c s)) :
      ContDiffAt ℝ ∞ (BEn s) q :=
    (hf s q hq).smul (contDiffAt_sphereProjectedGradient_of_contDiffAt (hf s q hq))
  have hTanEn (s : Bool) (q : LocalAmbient n) (hq : ‖q‖ = 1) : ⟪q, BEn s q⟫_ℝ = 0 := by
    change ⟪q, f s q • sphereProjectedGradient (f s) q⟫_ℝ = _
    rw [real_inner_smul_right, inner_sphereProjectedGradient_position hq, mul_zero]
  have hEnergy := integral_sphereRegions_stokes hM hc hSmoothEn hTanEn (g := fun _ => 1) contDiff_const
  rw [sphereDivergenceTest_one, setIntegral_congr_fun hΩ hEn] at hEnergy
  have hJumpEn : EqOn (sphereRegionJump M c BEn) (fun q => a q * b q) M := by
    intro q hq
    exact (sphereRegionJump_greenField_eq hM hc hTrace hq).trans
      (congrArg (fun t : ℝ => a q * t) (hCharge hq).symm)
  simp only [one_mul] at hEnergy
  rw [setIntegral_congr_fun hM.1.measurableSet hJumpEn] at hEnergy
  refine ⟨hEnergy, ?_⟩
  · let BR := canonicalSphereReillyField ∘ f
    let divFun := glueSphereRegions M c (sphereDivergence ∘ BR)
    let hessFun := glueSphereRegions M c (sphereHessianSquared ∘ f)
    have hSmoothR (s : Bool) (q : LocalAmbient n) (hq : q ∈ closure (Separation.region M c s)) :
        ContDiffAt ℝ ∞ (BR s) q := contDiffAt_canonicalSphereReillyField (hf s q hq)
    have hRSide (s : Bool) : EqOn divFun (fun q => -hessFun q - (n : ℝ) * energyFun q)
        (Separation.region M c s) := by
      intro q hq
      change glueSphereRegions M c (sphereDivergence ∘ BR) q = -
        glueSphereRegions M c (sphereHessianSquared ∘ f) q -
        (n : ℝ) * glueSphereRegions M c (fun s y => ‖gradient (f s) y‖ ^ 2) q
      rw [eqOn_glueSphereRegions (sphereDivergence ∘ BR) s hq,
        eqOn_glueSphereRegions (sphereHessianSquared ∘ f) s hq,
        eqOn_glueSphereRegions (fun s y => ‖gradient (f s) y‖ ^ 2) s hq]
      have hqS : ‖q‖ = 1 := by
        simpa only [Separation.Round, mem_sphere, dist_zero_right] using
          (Separation.region_subset M c s hq).1
      change sphereDivergence (canonicalSphereReillyField (f s)) q = _
      rw [sphereDivergence_canonicalSphereReillyField hqS ((hf s q (subset_closure hq)).of_le (by simp))
        (hE s q (subset_closure hq)), hHarmonic s q hq, zero_pow (by norm_num), zero_sub]
      rfl
    have hR : EqOn divFun (fun q => -hessFun q - (n : ℝ) * energyFun q) Ω := by
      change EqOn divFun (fun q => -hessFun q - (n : ℝ) * energyFun q) (Separation.Round n \ M)
      rw [← Separation.region_union M c]
      exact (hRSide false).union (hRSide true)
    have hReilly := integral_sphereRegions_stokes hM hc hSmoothR
      (fun _ _ hq => inner_canonicalSphereReillyField_position hq) (g := fun _ => 1) contDiff_const
    simp only [sphereDivergenceTest_one, one_mul] at hReilly
    rw [setIntegral_congr_fun hΩ hR, setIntegral_congr_fun hM.1.measurableSet
      (sphereRegionJump_reillyField_eq hM hc hf hE ha hb hTrace hCharge hΔ),
      integral_intrinsic_reillyFlux hM ha hb hL.continuous.continuousOn hΔ] at hReilly
    have hDivInt (B : Bool → LocalAmbient n → LocalAmbient n)
        (hB : ∀ s q, q ∈ closure (Separation.region M c s) → ContDiffAt ℝ ∞ (B s) q) :
        IntegrableOn (glueSphereRegions M c (sphereDivergence ∘ B)) Ω μHE[n + 1] :=
      integrableOn_glueSphereRegions hM hc (fun s q hq =>
        (continuousAt_sphereDivergence_of_contDiffAt ((hB s q hq).of_le (by simp))).continuousWithinAt)
    have hIntE : IntegrableOn energyFun Ω μHE[n + 1] := (hDivInt BEn hSmoothEn).congr_fun hEn hΩ
    have hIntH : IntegrableOn hessFun Ω μHE[n + 1] := by
      apply ((hDivInt BR hSmoothR).neg.sub (hIntE.const_mul (n : ℝ))).congr_fun _ hΩ
      intro q hq
      change -divFun q - (n : ℝ) * energyFun q = hessFun q
      rw [hR hq]
      ring
    have hNeg : IntegrableOn (fun q => -hessFun q) Ω μHE[n + 1] := hIntH.neg
    have hMult : IntegrableOn (fun q => (n : ℝ) * energyFun q) Ω μHE[n + 1] := hIntE.const_mul _
    have hN : (∫ q in Ω, -hessFun q ∂μHE[n + 1]) = -(∫ q in Ω, hessFun q ∂μHE[n + 1]) :=
      integral_neg hessFun
    rw [integral_sub hNeg hMult, hN, integral_const_mul, hEnergy] at hReilly
    change (∫ q in Ω, hessFun q ∂μHE[n + 1]) = _
    linarith

/-- Radial normalization of the classical representatives supplies the Euler condition
in the two-sided Reilly identity while retaining the prescribed boundary trace. -/
theorem classical_twoSided_reilly_radialExtension
    (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c)
    {f : Bool → LocalAmbient n → ℝ} {a : LocalAmbient n → ℝ} (ha : ContDiff ℝ ∞ a)
    (hf : ∀ s q, q ∈ closure (Separation.region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (hHarmonic : ∀ s q, q ∈ Separation.region M c s → Laplacian.laplacian (radialExtension (f s)) q = 0)
    (hTrace : ∀ s, EqOn (f s) a M) :
    let rad (s : Bool) := radialExtension (f s)
    ∃ b : LocalAmbient n → ℝ, ContDiff ℝ ∞ b ∧ EqOn b (sphereTraceCharge M c rad) M ∧
      (∫ q in sphere 0 1 \ M,
        glueSphereRegions M c (fun s y => ‖gradient (rad s) y‖ ^ 2) q ∂μHE[n + 1]) =
        ∫ q in M, a q * b q ∂μHE[n] ∧
      (∫ q in sphere 0 1 \ M,
        glueSphereRegions M c (sphereHessianSquared ∘ rad) q ∂μHE[n + 1]) =
        2 * dirichletForm M a b - (n : ℝ) * (∫ q in M, a q * b q ∂μHE[n]) := by
  intro rad
  have hf' (s : Bool) (q : LocalAmbient n) (hq : q ∈ closure (Separation.region M c s)) :
      ContDiffAt ℝ ∞ (rad s) q := by
    have hSub : closure (Separation.region M c s) ⊆ sphere 0 1 :=
      closure_minimal ((Separation.region_subset M c s).trans sdiff_subset) isClosed_sphere
    have hqUnit : ‖q‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hSub hq
    have hq0 : q ≠ 0 := by
      intro h
      simp [h] at hqUnit
    refine contDiffAt_radialExtension hq0 ?_
    rw [radialRetraction_eq_self_of_norm_eq_one hqUnit]
    exact hf s q hq
  exact classical_twoSided_reilly hM hc ha hf'
    (fun s q _ => Eventually.of_forall fun x => fderiv_radialExtension_self (f s) x)
    hHarmonic (fun s q hq => (radialExtension_eq_on_unit (f s) (hM.2.2.1 q hq)).trans (hTrace s hq))

end

end YauGap.Geometry
