module

public import YauGap.Geometry.ReillySphereStokes
public import YauGap.Geometry.Compatibility
public import YauGap.Green.Identity

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Set

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

/-- The contravariant boundary gradient is the pullback of the actual intrinsic
tangential gradient of the common trace. -/
theorem fderiv_boundaryGradientCoordinate_eq_surfaceGradient
    {M : Set (LocalAmbient n)} {U : Set (LocalModel n)}
    {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hPatch : Patch M U X) (hx : x ∈ U) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    {f a : LocalAmbient n → ℝ} (hf : DifferentiableAt ℝ f (X x))
    (ha : DifferentiableAt ℝ a (X x)) (hTrace : f ∘ X =ᶠ[𝓝 x] a ∘ X) :
    fderiv ℝ X x (boundaryGradientCoordinate X f x) = surfaceGradient M a (X x) := by
  have hX := (hPatch.2.1.contDiffAt (hPatch.1.mem_nhds hx)).differentiableAt (by simp)
  rw [boundaryGradientCoordinate_eq_of_trace hX hs (hPatch.2.2.1 x hx) hf ha hTrace,
    boundaryGradientCoordinate, fderiv_tangentCoordinate, surfaceGradient, surfaceTangent_eq_chart hPatch hx]
  change tangentProjection X x (roundGradient a (X x)) = tangentProjection X x (gradient a (X x))
  rw [roundGradient, roundProjection, map_sub, map_smul, tangentProjection_position_eq_zero hX hs,
    smul_zero, sub_zero]

/-- The sum of the outward Reilly fluxes is `Δ_M a · b - ⟨d_M a,d_M b⟩`, where
`a` is the common trace and `b` is the sum of the two outward normal derivatives. -/
theorem sphereReillyFields_flux_eq_intrinsic
    {M : Set (LocalAmbient n)} (hM : Hypersurface M) {U : Set (LocalModel n)}
    {X ν : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hPatch : Patch M U X) (hx : x ∈ U) (hν : IsLocalUnitNormal X ν x)
    {fLeft fRight a b L : LocalAmbient n → ℝ}
    (hfLeft : ContDiffAt ℝ 2 fLeft (X x)) (hfRight : ContDiffAt ℝ 2 fRight (X x))
    (hELeft : ∀ᶠ y in 𝓝 (X x), fderiv ℝ fLeft y y = 0)
    (hERight : ∀ᶠ y in 𝓝 (X x), fderiv ℝ fRight y y = 0)
    (ha : DifferentiableAt ℝ a (X x)) (hb : DifferentiableAt ℝ b (X x))
    (hTraceLeft : fLeft ∘ X =ᶠ[𝓝 x] a ∘ X) (hTraceRight : fRight ∘ X =ᶠ[𝓝 x] a ∘ X)
    (hNormal : normalDerivative X ν fLeft + normalDerivative X (-ν) fRight =ᶠ[𝓝 x] b ∘ X)
    (hL : Green.IsLaplacian M a L) :
    ⟪canonicalSphereReillyField fLeft (X x), ν x⟫_ℝ +
        ⟪canonicalSphereReillyField fRight (X x), -ν x⟫_ℝ =
      L (X x) * b (X x) - ⟪surfaceGradient M a (X x), surfaceGradient M b (X x)⟫_ℝ := by
  have hU : ∀ᶠ y in 𝓝 x, y ∈ U := hPatch.1.mem_nhds hx
  have hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1 := hU.mono fun y hy =>
    hM.2.2.1 _ (Area.patch_image_subset hPatch Subset.rfl ⟨y, hy, rfl⟩)
  have hX : ContDiffAt ℝ 2 X x := (hPatch.2.1.contDiffAt (hPatch.1.mem_nhds hx)).of_le (by simp)
  have hmin : sphericalMeanCurvature X x = 0 := by
    rw [sphericalMeanCurvature_eq_projected_normalTrace]
    exact hM.2.2.2.2 U X hPatch x hx
  have hL' : localLaplacian X (fLeft ∘ X) x = L (X x) :=
    (localLaplacian_congr hTraceLeft).trans (hL U X hPatch x hx)
  have hN : normalDerivative X ν fLeft x + normalDerivative X (-ν) fRight x = b (X x) :=
    hNormal.self_of_nhds
  have hPush := fderiv_boundaryGradientCoordinate_eq_surfaceGradient hPatch hx hs
    (hfLeft.differentiableAt (by norm_num)) ha hTraceLeft
  rw [sphereReillyFields_flux_opposite_normals hX hs (hPatch.2.2.1 x hx) hν hmin hfLeft hfRight
    hELeft hERight (hTraceLeft.trans hTraceRight.symm), hL', hN, hNormal.fderiv_eq (𝕜 := ℝ),
    ← inner_surfaceGradient_chartDiff hPatch hx hb, hPush, real_inner_comm]

/-- The integrated two-sided Reilly flux, expressed using Green's identity on the
actual minimal hypersurface. -/
theorem integral_intrinsic_reillyFlux
    {M : Set (LocalAmbient n)} (hM : Hypersurface M) {a b L : LocalAmbient n → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hL : ContinuousOn L M)
    (hΔ : Green.IsLaplacian M a L) :
    (∫ q in M, L q * b q - ⟪surfaceGradient M a q, surfaceGradient M b q⟫_ℝ ∂μHE[n]) =
      -2 * dirichletForm M a b := by
  change (∫ q, L q * b q - ⟪surfaceGradient M a q, surfaceGradient M b q⟫_ℝ ∂surfaceMeasure M) = _
  have hLb : Integrable (fun q => b q * L q) (surfaceMeasure M) :=
    surface_integrable_of_continuousOn hM (hb.continuous.continuousOn.mul hL)
  have hPair := integrable_surfaceGradient_inner hM (ha.of_le (by simp)) (hb.of_le (by simp))
  simp_rw [mul_comm (L _) (b _)]
  rw [integral_sub hLb hPair]
  change (∫ q, b q * L q ∂surfaceMeasure M) - dirichletForm M a b = _
  rw [Green.green_first hM ha hL hΔ hb]
  ring

end

end YauGap.Geometry
