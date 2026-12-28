module

public import YauGap.Geometry.ReillyTrace
public import YauGap.Geometry.ReillyDivergence
public import YauGap.Geometry.ReillyInterface
public import Mathlib.Analysis.InnerProductSpace.Laplacian

@[expose] public section

open scoped BigOperators InnerProductSpace Topology
open Filter Function Set

namespace YauGap.Geometry

noncomputable section

section Euclidean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem frameGradientEnergy_eq_half_norm_sq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (f : V → ℝ) (x : V) :
    frameGradientEnergy b f x = (1 / 2 : ℝ) * ‖gradient f x‖ ^ 2 := by
  simp only [frameGradientEnergy, directionalDerivative, ← inner_gradient_left,
    ← pow_two, ← Finset.mul_sum, b.sum_sq_inner_left]

omit [CompleteSpace V] in
theorem frameLaplacian_eq_laplacian_at {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x) :
    frameLaplacian b f x = Laplacian.laplacian f x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  simp only [frameLaplacian, directionalDerivative_eq_second hf, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The Reilly vector field of a radial extension, defined independently of any local frame. -/
def canonicalSphereReillyField (f : V → ℝ) (y : V) : V :=
  Laplacian.laplacian f y • sphereProjectedGradient f y -
    sphereProjectedGradient (fun z => (1 / 2 : ℝ) * ‖gradient f z‖ ^ 2) y

theorem sphereReillyField_eq_canonical_at {d : ℕ} (b : OrthonormalBasis (Fin (d + 1)) ℝ V)
    {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x) :
    sphereReillyField b f x = canonicalSphereReillyField f x := by
  have hG : frameGradientEnergy b f = fun z => (1 / 2 : ℝ) * ‖gradient f z‖ ^ 2 :=
    funext (frameGradientEnergy_eq_half_norm_sq b f)
  rw [sphereReillyField, canonicalSphereReillyField, frameLaplacian_eq_laplacian_at b hf, hG]

end Euclidean

section Chart

variable {n m : ℕ}

private def vectorDerivativeInnerForm (W : LocalModel m → LocalModel m) (q : LocalModel m) :
    LocalModel m →ₗ[ℝ] LocalModel m →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => ⟪fderiv ℝ W q u, v⟫_ℝ)
    (fun u v w => by rw [map_add, inner_add_left])
    (fun c u v => by rw [map_smul, real_inner_smul_left]; rfl)
    (fun u v w => by rw [inner_add_right])
    (fun c u v => by rw [real_inner_smul_right]; rfl)

/-- The coordinate metric trace of an ambient derivative agrees with contraction
in a tangent orthonormal basis. -/
theorem chartDivergence_comp_ambient
    {X : LocalModel n → LocalModel m} {W : LocalModel m → LocalModel m} {x : LocalModel n}
    (hX : DifferentiableAt ℝ X x) (hW : DifferentiableAt ℝ W (X x))
    (himm : Injective (fderiv ℝ X x))
    (b : OrthonormalBasis (Fin n) ℝ (LinearMap.range (fderiv ℝ X x).toLinearMap)) :
    chartDivergence X (W ∘ X) x =
      sphereDivergenceInFrame (fun i => (b i : LocalModel m)) W (X x) := by
  unfold chartDivergence
  simp only [fderiv_comp x hW hX, ContinuousLinearMap.comp_apply]
  exact metricTrace_bilinear_eq_sum_orthonormal himm b (vectorDerivativeInnerForm W (X x))

theorem chartDivergence_congr {X V W : LocalModel n → LocalModel m} {x : LocalModel n}
    (hVW : V =ᶠ[𝓝 x] W) : chartDivergence X V x = chartDivergence X W x := by
  unfold chartDivergence
  rw [hVW.fderiv_eq (𝕜 := ℝ)]

/-- Choose an orthonormal basis in the range of an injective chart differential. -/
def chartTangentBasis {X : LocalModel n → LocalModel m} {x : LocalModel n}
    (himm : Injective (fderiv ℝ X x)) :
    OrthonormalBasis (Fin n) ℝ (LinearMap.range (fderiv ℝ X x).toLinearMap) :=
  (stdOrthonormalBasis ℝ (LinearMap.range (fderiv ℝ X x).toLinearMap)).reindex
    (finCongr ((LinearMap.finrank_range_of_inj himm).trans finrank_euclideanSpace_fin))

theorem inner_chart_position_derivative_eq_zero
    {X : LocalModel n → LocalModel m} {x u : LocalModel n}
    (hX : DifferentiableAt ℝ X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1) :
    ⟪X x, fderiv ℝ X x u⟫_ℝ = 0 := by
  have hinner := hX.hasFDerivAt.inner ℝ hX.hasFDerivAt
  have heq : (fun y => ⟪X y, X y⟫_ℝ) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    hs.mono fun y hy => by
      change ⟪X y, X y⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, hy, one_pow]
  have hzero := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq heq).fderiv
  have h := congrArg (fun L : LocalModel n →L[ℝ] ℝ => L u) (hinner.fderiv.symm.trans hzero)
  change ⟪X x, fderiv ℝ X x u⟫_ℝ + ⟪fderiv ℝ X x u, X x⟫_ℝ = 0 at h
  rw [real_inner_comm (X x) (fderiv ℝ X x u)] at h
  linarith

/-- The invariant sphere Reilly field has the expected divergence in a regular sphere chart.
The scalar input is a radially constant extension near the image point. -/
theorem chartDivergence_canonicalSphereReillyField
    {X : LocalModel (n + 1) → LocalAmbient n} {x : LocalModel (n + 1)}
    (hX : DifferentiableAt ℝ X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : Injective (fderiv ℝ X x))
    {f : LocalAmbient n → ℝ} (hf : ContDiffAt ℝ 3 f (X x))
    (hE : ∀ᶠ y in 𝓝 (X x), fderiv ℝ f y y = 0) :
    chartDivergence X (canonicalSphereReillyField f ∘ X) x =
      (Laplacian.laplacian f (X x)) ^ 2 -
        frameHessianSquared (fun i => (chartTangentBasis himm i : LocalAmbient n)) f (X x) -
        (n : ℝ) * ‖gradient f (X x)‖ ^ 2 := by
  let q := X x
  let b := chartTangentBasis himm
  let e (i : Fin (n + 1)) : LocalAmbient n := b i
  let eFull : Fin (n + 2) → LocalAmbient n := Fin.cons q e
  let W := sphereReillyField eFull f
  have he : Orthonormal ℝ eFull := by
    change Orthonormal ℝ (Matrix.vecCons q e)
    refine orthonormal_vecCons_iff.mpr ⟨hs.self_of_nhds, ?_, b.orthonormal⟩
    intro i
    obtain ⟨u, hu⟩ := (b i).property
    change ⟪X x, (b i : LocalAmbient n)⟫_ℝ = 0
    rw [← hu]
    exact inner_chart_position_derivative_eq_zero hX hs
  have hSpan := he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  let B := OrthonormalBasis.mk he hSpan.ge
  have hB : (B : Fin (n + 2) → LocalAmbient n) = eFull := OrthonormalBasis.coe_mk he hSpan.ge
  have hf2 : ContDiffAt ℝ 2 f q := hf.of_le (by norm_num)
  have hW : DifferentiableAt ℝ W q := differentiableAt_sphereReillyField eFull hf
  have hNear : W =ᶠ[𝓝 q] canonicalSphereReillyField f :=
    (hf2.eventually (by decide)).mono fun _ hy => by
      simpa only [W, hB] using sphereReillyField_eq_canonical_at B hy
  have hWcomp : W ∘ X =ᶠ[𝓝 x] canonicalSphereReillyField f ∘ X :=
    hX.continuousAt.tendsto.eventually hNear
  have hL : sphericalFrameLaplacian e f q = Laplacian.laplacian f q := by
    have h0 : ∀ᶠ y in 𝓝 q, fderiv ℝ f y y = (0 : ℝ) * f y :=
      hE.mono fun _ hy => by rw [zero_mul, hy]
    rw [sphericalFrameLaplacian_eq_of_euler e hf2 0 h0]
    change frameLaplacian eFull f q - _ * fderiv ℝ f q q = _
    rw [hE.self_of_nhds, mul_zero, sub_zero, ← hB, frameLaplacian_eq_laplacian_at B hf2]
  have hEnergy : frameGradientEnergy e f q = (1 / 2 : ℝ) * ‖gradient f q‖ ^ 2 := by
    have heq := frameGradientEnergy_cons_of_rayConstant e
      (show directionalDerivative f q q = 0 from hE.self_of_nhds)
    change frameGradientEnergy eFull f q = _ at heq
    rw [← heq, ← hB, frameGradientEnergy_eq_half_norm_sq B]
  change chartDivergence X (canonicalSphereReillyField f ∘ X) x = _
  rw [← chartDivergence_congr hWcomp, chartDivergence_comp_ambient hX hW himm b]
  change sphereDivergenceInFrame e (sphereReillyField (Fin.cons q e) f) q = _
  rw [sphereDivergenceInFrame_reillyField e hf he hE, hL, hEnergy]
  push_cast
  ring

/-- The chart-independent Reilly field has the pointwise normal flux computed from
the hypersurface chart and its selected unit normal. -/
theorem inner_canonicalSphereReillyField_eq_boundaryFlux
    {X ν : LocalModel n → LocalAmbient n} {x : LocalModel n} {f : LocalAmbient n → ℝ}
    (hX : DifferentiableAt ℝ X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : Injective (fderiv ℝ X x)) (hν : IsLocalUnitNormal X ν x)
    (hf : ContDiffAt ℝ 2 f (X x)) (hE : ∀ᶠ q in 𝓝 (X x), fderiv ℝ f q q = 0) :
    ⟪canonicalSphereReillyField f (X x), ν x⟫_ℝ = reillyBoundaryFlux X ν f x := by
  let b := chartTangentBasis himm
  let e := adaptedSphereFrame (ν x) b
  let eFull : Fin (n + 2) → LocalAmbient n := Fin.cons (X x) e
  obtain ⟨hνnorm, hνmem⟩ := hν.2.self_of_nhds
  have he : Orthonormal ℝ eFull := orthonormal_adaptedSphereFrame hX hs hνnorm hνmem b
  have hSpan : Submodule.span ℝ (Set.range eFull) = ⊤ :=
    he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  let B := OrthonormalBasis.mk he hSpan.ge
  have hB : (B : Fin (n + 2) → LocalAmbient n) = eFull := OrthonormalBasis.coe_mk he hSpan.ge
  rw [← sphereReillyField_eq_canonical_at B hf, hB]
  exact inner_adaptedReillyField_eq_boundaryFlux hX hs himm hν hf hE b

end Chart

end

end YauGap.Geometry
