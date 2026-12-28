module

public import YauGap.Geometry.ReillySphereChart
public import YauGap.Geometry.ReillySphereCollar
public import YauGap.Geometry.ReillyChartDivergence
public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace Matrix Topology
open Filter Function

namespace YauGap.Geometry

noncomputable section

variable {n m : ℕ}

/-- Contravariant coordinates of the projection of an ambient field onto a chart. -/
def chartPullbackVector (X : LocalModel n → LocalModel m) (W : LocalModel m → LocalModel m)
    (x : LocalModel n) : LocalModel n :=
  WithLp.toLp 2 (fun i => ∑ j, (Area.chartGram X x)⁻¹ i j *
    ⟪W (X x), fderiv ℝ X x (coordinateVector j)⟫_ℝ)

theorem fderiv_chartPullbackVector {X : LocalModel n → LocalModel m}
    {W : LocalModel m → LocalModel m} {x : LocalModel n}
    (himm : Injective (fderiv ℝ X x))
    (hW : W (X x) ∈ LinearMap.range (fderiv ℝ X x).toLinearMap) :
    fderiv ℝ X x (chartPullbackVector X W x) = W (X x) := by
  obtain ⟨u, hu⟩ := hW
  have hu' : fderiv ℝ X x u = W (X x) := hu
  rw [← hu']
  apply congrArg (fderiv ℝ X x)
  ext i
  change (∑ j, (Area.chartGram X x)⁻¹ i j *
    ⟪W (X x), fderiv ℝ X x (coordinateVector j)⟫_ℝ) = u i
  rw [← hu']
  exact inverseGram_inner_tangent_coordinate himm u i

theorem contDiffAt_chartPullbackVector {X : LocalModel n → LocalModel m}
    {W : LocalModel m → LocalModel m} {x : LocalModel n}
    (hX : ContDiffAt ℝ ∞ X x) (hW : ContDiffAt ℝ ∞ W (X x))
    (himm : Injective (fderiv ℝ X x)) : ContDiffAt ℝ ∞ (chartPullbackVector X W) x := by
  let ψ := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let V (j : Fin n) (z : LocalModel n) := fderiv ℝ X z (coordinateVector j)
  have hV (j : Fin n) : ContDiffAt ℝ ∞ (V j) x :=
    (ContinuousLinearMap.apply ℝ (LocalModel m) (coordinateVector j)).contDiff.contDiffAt.comp x
      (hX.fderiv_right (by simp))
  have hGram (i j : Fin n) : ContDiffAt ℝ ∞ (fun z => Area.chartGram X z i j) x := by
    change ContDiffAt ℝ ∞ (fun z => ⟪V i z, V j z⟫_ℝ) x
    exact (hV i).inner ℝ (hV j)
  have hdet := (chartGram_posDef himm).det_pos.ne'
  apply ψ.toContinuousLinearMap.contDiff.contDiffAt.comp x
  apply contDiffAt_pi.mpr
  intro i
  apply ContDiffAt.sum
  intro j _
  exact (contDiffAt_inverse_entry hGram hdet i j).mul ((hW.comp x hX).inner ℝ (hV j))

/-- On a regular sphere chart, all vectors orthogonal to the position are tangent. -/
theorem range_fderiv_eq_sphereTangentPlane
    {X : LocalModel (n + 1) → LocalAmbient n} {x : LocalModel (n + 1)}
    (hX : DifferentiableAt ℝ X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : Injective (fderiv ℝ X x)) :
    LinearMap.range (fderiv ℝ X x).toLinearMap = sphereTangentPlane (X x) := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨w, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (inner_chart_position_derivative_eq_zero hX hs)
  · have : Fact (Module.finrank ℝ (LocalAmbient n) = (n + 1) + 1) := ⟨finrank_euclideanSpace_fin⟩
    have hne : X x ≠ 0 := by
      intro h
      have hh := hs.self_of_nhds
      simp [h] at hh
    rw [LinearMap.finrank_range_of_inj himm, finrank_euclideanSpace_fin]
    exact (Submodule.finrank_orthogonal_span_singleton hne).le

/-- Divergence of an ambient field along the unit sphere, with its radial derivative omitted. -/
def sphereDivergence (W : LocalAmbient n → LocalAmbient n) (q : LocalAmbient n) : ℝ :=
  LinearMap.trace ℝ (LocalAmbient n) (fderiv ℝ W q).toLinearMap - ⟪fderiv ℝ W q q, q⟫_ℝ

/-- Multiplying a tangent sphere field by a scalar cutoff gives the usual divergence product rule. -/
theorem sphereDivergence_smul
    {W : LocalAmbient n → LocalAmbient n} {g : LocalAmbient n → ℝ} {q : LocalAmbient n}
    (hW : DifferentiableAt ℝ W q) (hg : DifferentiableAt ℝ g q) (hWt : ⟪W q, q⟫_ℝ = 0) :
    sphereDivergence (fun y => g y • W y) q =
      g q * sphereDivergence W q + fderiv ℝ g q (W q) := by
  have hD := hg.hasFDerivAt.smul hW.hasFDerivAt
  change HasFDerivAt (fun y => g y • W y) _ q at hD
  rw [sphereDivergence, hD.fderiv]
  change LinearMap.trace ℝ (LocalAmbient n)
    (g q • (fderiv ℝ W q).toLinearMap + (fderiv ℝ g q).toLinearMap.smulRight (W q)) -
    ⟪g q • (fderiv ℝ W q q) + fderiv ℝ g q q • W q, q⟫_ℝ = _
  simp only [map_add, LinearMap.map_smul, LinearMap.trace_smulRight, smul_eq_mul,
    ContinuousLinearMap.coe_coe, inner_add_left, real_inner_smul_left, hWt, mul_zero,
    add_zero, sphereDivergence]
  ring

theorem sphereDivergence_add
    {W Z : LocalAmbient n → LocalAmbient n} {q : LocalAmbient n}
    (hW : DifferentiableAt ℝ W q) (hZ : DifferentiableAt ℝ Z q) :
    sphereDivergence (fun y => W y + Z y) q = sphereDivergence W q + sphereDivergence Z q := by
  have hD := hW.hasFDerivAt.add hZ.hasFDerivAt
  change HasFDerivAt (fun y => W y + Z y) _ q at hD
  rw [sphereDivergence, hD.fderiv]
  change LinearMap.trace ℝ (LocalAmbient n) ((fderiv ℝ W q).toLinearMap +
    (fderiv ℝ Z q).toLinearMap) - ⟪fderiv ℝ W q q + fderiv ℝ Z q q, q⟫_ℝ = _
  simp only [map_add, inner_add_left, sphereDivergence]
  ring

theorem sphereDivergence_eq_frame (W : LocalAmbient n → LocalAmbient n)
    {q : LocalAmbient n} {e : Fin (n + 1) → LocalAmbient n}
    (he : Orthonormal ℝ (Fin.cons q e)) :
    sphereDivergence W q = sphereDivergenceInFrame e W q := by
  let eFull : Fin (n + 2) → LocalAmbient n := Fin.cons q e
  have hSpan := he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  let b := OrthonormalBasis.mk he hSpan.ge
  have hb : (b : Fin (n + 2) → LocalAmbient n) = eFull := OrthonormalBasis.coe_mk _ _
  rw [sphereDivergence, LinearMap.trace_eq_sum_inner _ b, Fin.sum_univ_succ]
  simp only [ContinuousLinearMap.coe_coe, hb, eFull, Fin.cons_zero,
    Fin.cons_succ, sphereDivergenceInFrame]
  rw [real_inner_comm q (fderiv ℝ W q q)]
  have heq : (∑ i, ⟪e i, fderiv ℝ W q (e i)⟫_ℝ) = ∑ i, ⟪fderiv ℝ W q (e i), e i⟫_ℝ :=
    Finset.sum_congr rfl fun _ _ => real_inner_comm _ _
  rw [heq]
  ring

theorem chartDivergence_comp_ambientSphere
    {X : LocalModel (n + 1) → LocalAmbient n} {x : LocalModel (n + 1)}
    (hX : DifferentiableAt ℝ X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : Injective (fderiv ℝ X x))
    {W : LocalAmbient n → LocalAmbient n} (hW : DifferentiableAt ℝ W (X x)) :
    chartDivergence X (W ∘ X) x = sphereDivergence W (X x) := by
  let b := chartTangentBasis himm
  rw [chartDivergence_comp_ambient hX hW himm b, sphereDivergence_eq_frame]
  change Orthonormal ℝ (Matrix.vecCons (X x) (fun i => (b i : LocalAmbient n)))
  refine orthonormal_vecCons_iff.mpr ⟨hs.self_of_nhds, ?_, b.orthonormal⟩
  intro i
  obtain ⟨u, hu⟩ := (b i).property
  change ⟪X x, (b i : LocalAmbient n)⟫_ℝ = 0
  rw [← hu]
  exact inner_chart_position_derivative_eq_zero hX hs

theorem chartDivergence_chartPullbackVector
    {X : LocalModel (n + 1) → LocalAmbient n} {x : LocalModel (n + 1)}
    (hX : DifferentiableAt ℝ X x)
    (hXnear : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ X y ∧ ‖X y‖ = 1 ∧ Injective (fderiv ℝ X y))
    {W : LocalAmbient n → LocalAmbient n} (hW : DifferentiableAt ℝ W (X x))
    (hWt : ∀ q, ‖q‖ = 1 → ⟪q, W q⟫_ℝ = 0) :
    chartDivergence X (fun y => fderiv ℝ X y (chartPullbackVector X W y)) x =
      sphereDivergence W (X x) := by
  have heq : (fun y => fderiv ℝ X y (chartPullbackVector X W y)) =ᶠ[𝓝 x] W ∘ X := by
    filter_upwards [hXnear, hXnear.eventually_nhds] with y hy hyn
    apply fderiv_chartPullbackVector hy.2.2
    rw [range_fderiv_eq_sphereTangentPlane hy.1 (hyn.mono fun z hz => hz.2.1) hy.2.2]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hWt _ hy.2.1)
  rw [chartDivergence_congr heq]
  exact chartDivergence_comp_ambientSphere hX (hXnear.mono fun y hy => hy.2.1)
    hXnear.self_of_nhds.2.2 hW

theorem continuousAt_sphereDivergence_of_contDiffAt
    {W : LocalAmbient n → LocalAmbient n} {q : LocalAmbient n}
    (hW : ContDiffAt ℝ 1 W q) : ContinuousAt (sphereDivergence W) q := by
  let b := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  change ContinuousAt (fun z => LinearMap.trace ℝ (LocalAmbient n) (fderiv ℝ W z).toLinearMap -
    ⟪fderiv ℝ W z z, z⟫_ℝ) q
  simp_rw [LinearMap.trace_eq_sum_inner _ b, ContinuousLinearMap.coe_coe]
  have hD := hW.continuousAt_fderiv (by norm_num)
  have hsum : ContinuousAt (fun z => ∑ i, ⟪b i, fderiv ℝ W z (b i)⟫_ℝ) q :=
    tendsto_finsetSum _ fun i _ => continuousAt_const.inner (hD.clm_apply continuousAt_const)
  exact hsum.sub ((hD.clm_apply continuousAt_id).inner continuousAt_id)

theorem inner_sphereProjectedGradient_position {f : LocalAmbient n → ℝ}
    {q : LocalAmbient n} (hq : ‖q‖ = 1) : ⟪q, sphereProjectedGradient f q⟫_ℝ = 0 := by
  rw [sphereProjectedGradient, roundProjection, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hq, one_pow, mul_one, real_inner_comm q (gradient f q), sub_self]

theorem inner_canonicalSphereReillyField_position {f : LocalAmbient n → ℝ}
    {q : LocalAmbient n} (hq : ‖q‖ = 1) : ⟪q, canonicalSphereReillyField f q⟫_ℝ = 0 := by
  rw [canonicalSphereReillyField, inner_sub_right, real_inner_smul_right,
    inner_sphereProjectedGradient_position hq, inner_sphereProjectedGradient_position hq,
    mul_zero, sub_self]

theorem contDiffAt_sphereGradient_of_contDiffAt
    {f : LocalAmbient n → ℝ} {q : LocalAmbient n} (hf : ContDiffAt ℝ ∞ f q) :
    ContDiffAt ℝ ∞ (gradient f) q := by
  let T := (InnerProductSpace.toDual ℝ (LocalAmbient n)).symm.toContinuousLinearEquiv
  exact T.contDiff.contDiffAt.comp q (hf.fderiv_right (by simp))

theorem contDiffAt_sphereProjectedGradient_of_contDiffAt
    {f : LocalAmbient n → ℝ} {q : LocalAmbient n} (hf : ContDiffAt ℝ ∞ f q) :
    ContDiffAt ℝ ∞ (sphereProjectedGradient f) q := by
  let h := contDiffAt_sphereGradient_of_contDiffAt hf
  exact h.sub ((h.inner ℝ contDiffAt_id).smul contDiffAt_id)

theorem contDiffAt_canonicalSphereReillyField
    {f : LocalAmbient n → ℝ} {q : LocalAmbient n} (hf : ContDiffAt ℝ ∞ f q) :
    ContDiffAt ℝ ∞ (canonicalSphereReillyField f) q := by
  let b := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  have hL : ContDiffAt ℝ ∞ (Laplacian.laplacian f) q := by
    simp_rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b,
      iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hd := (hf.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
    exact ContDiffAt.sum (fun i _ => (hd.clm_apply (contDiffAt_const (c := b i))).clm_apply
      (contDiffAt_const (c := b i)))
  have hG := contDiffAt_sphereGradient_of_contDiffAt hf
  have hEnergy : ContDiffAt ℝ ∞ (fun z => (1 / 2 : ℝ) * ‖gradient f z‖ ^ 2) q := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact contDiffAt_const.mul (hG.inner ℝ hG)
  exact (hL.smul (contDiffAt_sphereProjectedGradient_of_contDiffAt hf)).sub
    (contDiffAt_sphereProjectedGradient_of_contDiffAt hEnergy)

theorem frameHessianSquared_eq_trace_adjoint_comp
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (LocalAmbient n))
    {f : LocalAmbient n → ℝ} {q : LocalAmbient n} (hf : ContDiffAt ℝ 2 f q) :
    frameHessianSquared b f q = LinearMap.trace ℝ (LocalAmbient n)
      ((fderiv ℝ (gradient f) q).toLinearMap.adjoint ∘ₗ (fderiv ℝ (gradient f) q).toLinearMap) := by
  let A := (fderiv ℝ (gradient f) q).toLinearMap
  rw [LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro j _
  simp only [directionalDerivative_eq_second hf, ← inner_fderiv_gradient_eq_second hf]
  change (∑ i, ⟪A (b j), b i⟫_ℝ ^ 2) = ⟪b j, A.adjoint (A (b j))⟫_ℝ
  rw [b.sum_sq_inner_left, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- The squared spherical Hessian norm of a radially constant extension.
The ambient squared norm contains two copies of the squared tangent gradient norm. -/
def sphereHessianSquared (f : LocalAmbient n → ℝ) (q : LocalAmbient n) : ℝ :=
  frameHessianSquared (EuclideanSpace.basisFun (Fin (n + 2)) ℝ) f q -
    2 * ‖gradient f q‖ ^ 2

theorem sphereHessianSquared_eq_frame {f : LocalAmbient n → ℝ} {q : LocalAmbient n}
    {e : Fin (n + 1) → LocalAmbient n} (hf : ContDiffAt ℝ 2 f q)
    (he : Orthonormal ℝ (Fin.cons q e)) (hE : ∀ᶠ y in 𝓝 q, fderiv ℝ f y y = 0) :
    sphereHessianSquared f q = frameHessianSquared e f q := by
  let eFull : Fin (n + 2) → LocalAmbient n := Fin.cons q e
  have hSpan := he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  let b := OrthonormalBasis.mk he hSpan.ge
  have hb : (b : Fin (n + 2) → LocalAmbient n) = eFull := OrthonormalBasis.coe_mk _ _
  have hF : frameHessianSquared (EuclideanSpace.basisFun (Fin (n + 2)) ℝ) f q =
      frameHessianSquared eFull f q := by
    rw [← hb, frameHessianSquared_eq_trace_adjoint_comp _ hf,
      frameHessianSquared_eq_trace_adjoint_comp _ hf]
  have hG := frameGradientEnergy_cons_of_rayConstant e
    (show directionalDerivative f q q = 0 from hE.self_of_nhds)
  change frameGradientEnergy eFull f q = _ at hG
  rw [sphereHessianSquared, hF, frameHessianSquared_cons_of_rayConstant e hf hE,
    ← hG, ← hb, frameGradientEnergy_eq_half_norm_sq b]
  ring

/-- The Bochner–Reilly divergence identity expressed by frame-independent quantities. -/
theorem sphereDivergence_canonicalSphereReillyField
    {f : LocalAmbient n → ℝ} {q : LocalAmbient n} (hq : ‖q‖ = 1)
    (hf : ContDiffAt ℝ 3 f q) (hE : ∀ᶠ y in 𝓝 q, fderiv ℝ f y y = 0) :
    sphereDivergence (canonicalSphereReillyField f) q =
      (Laplacian.laplacian f q) ^ 2 - sphereHessianSquared f q - (n : ℝ) * ‖gradient f q‖ ^ 2 := by
  let T := sphereTangentPlane q
  have hT : Module.finrank ℝ T = n + 1 := by
    have : Fact (Module.finrank ℝ (LocalAmbient n) = (n + 1) + 1) := ⟨finrank_euclideanSpace_fin⟩
    apply Submodule.finrank_orthogonal_span_singleton
    intro h
    simp [h] at hq
  let b := (stdOrthonormalBasis ℝ T).reindex (finCongr hT)
  let e (i : Fin (n + 1)) : LocalAmbient n := b i
  let eFull : Fin (n + 2) → LocalAmbient n := Fin.cons q e
  have he : Orthonormal ℝ eFull := by
    change Orthonormal ℝ (Matrix.vecCons q e)
    refine orthonormal_vecCons_iff.mpr ⟨hq, ?_, b.orthonormal⟩
    intro i
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property
  have hSpan := he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  let B := OrthonormalBasis.mk he hSpan.ge
  have hB : (B : Fin (n + 2) → LocalAmbient n) = eFull := OrthonormalBasis.coe_mk _ _
  let W := sphereReillyField eFull f
  have hf2 : ContDiffAt ℝ 2 f q := hf.of_le (by norm_num)
  have hNear : W =ᶠ[𝓝 q] canonicalSphereReillyField f :=
    (hf2.eventually (by decide)).mono fun _ hy => by
      simpa only [W, hB] using sphereReillyField_eq_canonical_at B hy
  have hD : sphereDivergence W q = sphereDivergence (canonicalSphereReillyField f) q := by
    unfold sphereDivergence
    rw [hNear.fderiv_eq (𝕜 := ℝ)]
  have hL : sphericalFrameLaplacian e f q = Laplacian.laplacian f q := by
    have h0 : ∀ᶠ y in 𝓝 q, fderiv ℝ f y y = (0 : ℝ) * f y :=
      hE.mono fun _ hy => by rw [zero_mul, hy]
    rw [sphericalFrameLaplacian_eq_of_euler e hf2 0 h0]
    change frameLaplacian eFull f q - _ * fderiv ℝ f q q = _
    rw [hE.self_of_nhds, mul_zero, sub_zero, ← hB, frameLaplacian_eq_laplacian_at B hf2]
  have hEnergy := frameGradientEnergy_cons_of_rayConstant e
    (show directionalDerivative f q q = 0 from hE.self_of_nhds)
  change frameGradientEnergy eFull f q = _ at hEnergy
  rw [← hB, frameGradientEnergy_eq_half_norm_sq B] at hEnergy
  rw [← hD, sphereDivergence_eq_frame W he, sphereHessianSquared_eq_frame hf2 he hE]
  change sphereDivergenceInFrame e (sphereReillyField (Fin.cons q e) f) q = _
  rw [sphereDivergenceInFrame_reillyField e hf he hE, hL, ← hEnergy]
  push_cast
  ring

end

end YauGap.Geometry
