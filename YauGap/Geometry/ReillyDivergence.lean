module

public import YauGap.Geometry.ReillyBochner
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

open scoped BigOperators InnerProductSpace Topology
open Filter Function

namespace YauGap.Geometry

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Ambient expression for the spherical gradient of the restricted function. -/
def sphereProjectedGradient (f : V → ℝ) (x : V) : V :=
  roundProjection x (gradient f x)

theorem sphereProjectedGradient_inner_of_tangent (f : V → ℝ) {x u : V}
    (hu : ⟪x, u⟫_ℝ = 0) : ⟪sphereProjectedGradient f x, u⟫_ℝ = fderiv ℝ f x u := by
  rw [sphereProjectedGradient, roundProjection, inner_sub_left, real_inner_smul_left, hu,
    mul_zero, sub_zero, inner_gradient_left]

private theorem differentiableAt_gradient_of_contDiffAt_two {f : V → ℝ} {x : V}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (gradient f) x := by
  let T : (V →L[ℝ] ℝ) →L[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact T.differentiableAt.comp x
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one)

theorem inner_fderiv_gradient_eq_second {f : V → ℝ} {x : V}
    (hf : ContDiffAt ℝ 2 f x) (u v : V) :
    ⟪fderiv ℝ (gradient f) x u, v⟫_ℝ = fderiv ℝ (fderiv ℝ f) x u v := by
  have hGrad := differentiableAt_gradient_of_contDiffAt_two hf
  have hff := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hL := hGrad.hasFDerivAt.inner ℝ (hasFDerivAt_const (𝕜 := ℝ) v x)
  have hR := hff.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)
  have heq : (fun y => ⟪gradient f y, v⟫_ℝ) = (fun y => fderiv ℝ f y v) :=
    funext fun y => inner_gradient_left
  have hh := congrArg (fun L : V →L[ℝ] ℝ => L u)
    (hL.fderiv.symm.trans ((congrArg (fun g => fderiv ℝ g x) heq).trans hR.fderiv))
  change ⟪gradient f x, 0⟫_ℝ + ⟪fderiv ℝ (gradient f) x u, v⟫_ℝ =
    fderiv ℝ f x 0 + fderiv ℝ (fderiv ℝ f) x u v at hh
  simpa only [inner_zero_right, map_zero, zero_add] using hh

private theorem hasFDerivAt_sphereProjectedGradient {f : V → ℝ} {x : V}
    (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (sphereProjectedGradient f)
      (fderiv ℝ (gradient f) x -
        (⟪gradient f x, x⟫_ℝ • ContinuousLinearMap.id ℝ V +
          (fderiv ℝ (fun y => ⟪gradient f y, y⟫_ℝ) x).smulRight x)) x := by
  have hg := (differentiableAt_gradient_of_contDiffAt_two hf).hasFDerivAt
  have hα := (hg.inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)).differentiableAt.hasFDerivAt
  exact hg.sub (hα.smul (hasFDerivAt_id (𝕜 := ℝ) x))

theorem inner_fderiv_sphereProjectedGradient {f : V → ℝ} {x u v : V}
    (hf : ContDiffAt ℝ 2 f x) (hv : ⟪x, v⟫_ℝ = 0) :
    ⟪fderiv ℝ (sphereProjectedGradient f) x u, v⟫_ℝ =
      fderiv ℝ (fderiv ℝ f) x u v - fderiv ℝ f x x * ⟪u, v⟫_ℝ := by
  rw [(hasFDerivAt_sphereProjectedGradient hf).fderiv]
  change ⟪fderiv ℝ (gradient f) x u -
    (⟪gradient f x, x⟫_ℝ • u + fderiv ℝ (fun y => ⟪gradient f y, y⟫_ℝ) x u • x), v⟫_ℝ = _
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hv, mul_zero,
    add_zero, inner_fderiv_gradient_eq_second hf, inner_gradient_left]

/-- Divergence at a sphere point, computed in a tangent orthonormal frame. The
normal component of each ambient derivative drops out of this contraction. -/
def sphereDivergenceInFrame {d : ℕ} (e : Fin d → V) (W : V → V) (x : V) : ℝ :=
  ∑ i, ⟪fderiv ℝ W x (e i), e i⟫_ℝ

theorem sphereDivergenceInFrame_gradient {d : ℕ} (e : Fin d → V)
    {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x) (he : Orthonormal ℝ (Fin.cons x e)) :
    sphereDivergenceInFrame e (sphereProjectedGradient f) x = sphericalFrameLaplacian e f x := by
  rw [← sphericalHessianTrace_eq_sphericalFrameLaplacian e he hf]
  apply Finset.sum_congr rfl
  intro i _
  have hv : ⟪x, e i⟫_ℝ = 0 := by
    have hi := he.2 (Fin.succ_ne_zero i).symm
    simpa only [Fin.cons_zero, Fin.cons_succ] using hi
  exact inner_fderiv_sphereProjectedGradient hf hv

theorem sphereDivergenceInFrame_smul_gradient {d : ℕ} (e : Fin d → V)
    {a f : V → ℝ} {x : V} (ha : DifferentiableAt ℝ a x) (hf : ContDiffAt ℝ 2 f x)
    (he : Orthonormal ℝ (Fin.cons x e)) :
    sphereDivergenceInFrame e (fun y => a y • sphereProjectedGradient f y) x =
      a x * sphericalFrameLaplacian e f x +
        ∑ i, directionalDerivative a (e i) x * directionalDerivative f (e i) x := by
  have hprod (i : Fin d) :
      ⟪fderiv ℝ (fun y => a y • sphereProjectedGradient f y) x (e i), e i⟫_ℝ =
        a x * ⟪fderiv ℝ (sphereProjectedGradient f) x (e i), e i⟫_ℝ +
          directionalDerivative a (e i) x * directionalDerivative f (e i) x := by
    have hG := (hasFDerivAt_sphereProjectedGradient hf).differentiableAt.hasFDerivAt
    have hD := ha.hasFDerivAt.smul hG
    change HasFDerivAt (fun y => a y • sphereProjectedGradient f y) _ x at hD
    rw [hD.fderiv]
    change ⟪a x • fderiv ℝ (sphereProjectedGradient f) x (e i) +
      fderiv ℝ a x (e i) • sphereProjectedGradient f x, e i⟫_ℝ = _
    have hv : ⟪x, e i⟫_ℝ = 0 := by
      have hi := he.2 (Fin.succ_ne_zero i).symm
      simpa only [Fin.cons_zero, Fin.cons_succ] using hi
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      sphereProjectedGradient_inner_of_tangent f hv]
    rfl
  rw [← sphereDivergenceInFrame_gradient e hf he]
  unfold sphereDivergenceInFrame
  simp_rw [hprod, Finset.sum_add_distrib, Finset.mul_sum]

omit [CompleteSpace V] in
/-- The frame divergence is linear under subtraction of differentiable vector fields. -/
theorem sphereDivergenceInFrame_sub {d : ℕ} (e : Fin d → V)
    {W Z : V → V} {x : V} (hW : DifferentiableAt ℝ W x) (hZ : DifferentiableAt ℝ Z x) :
    sphereDivergenceInFrame e (fun y => W y - Z y) x =
      sphereDivergenceInFrame e W x - sphereDivergenceInFrame e Z x := by
  unfold sphereDivergenceInFrame
  rw [← Finset.sum_sub_distrib, fderiv_fun_sub hW hZ]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪fderiv ℝ W x (e i) - fderiv ℝ Z x (e i), e i⟫_ℝ = _
  rw [inner_sub_left]

omit [CompleteSpace V] in
private theorem differentiableAt_frameLaplacian {ι : Type*} [Fintype ι] (e : ι → V)
    {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 3 f x) :
    DifferentiableAt ℝ (frameLaplacian e f) x := by
  unfold frameLaplacian
  apply DifferentiableAt.fun_sum
  intro j _
  have h₁ := contDiffAt_directionalDerivative hf (k := 2) (by norm_num) (e j)
  exact (contDiffAt_directionalDerivative h₁ (k := 1) (by norm_num) (e j)).differentiableAt_one

/-- The Reilly vector field for a radial extension. A fixed full orthonormal basis is
used for the Euclidean Laplacian of the extension and for its half gradient norm. -/
def sphereReillyField {d : ℕ} (b : Fin (d + 1) → V) (f : V → ℝ) (x : V) : V :=
  frameLaplacian b f x • sphereProjectedGradient f x -
    sphereProjectedGradient (frameGradientEnergy b f) x

theorem differentiableAt_sphereReillyField {d : ℕ} (b : Fin (d + 1) → V)
    {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 3 f x) :
    DifferentiableAt ℝ (sphereReillyField b f) x := by
  have hL := differentiableAt_frameLaplacian b hf
  have hf2 : ContDiffAt ℝ 2 f x := hf.of_le (by norm_num)
  have hG := contDiffAt_frameGradientEnergy b hf
  exact ((hL.hasFDerivAt.smul (hasFDerivAt_sphereProjectedGradient hf2)).sub
    (hasFDerivAt_sphereProjectedGradient hG)).differentiableAt

/-- Pointwise Reilly divergence identity for a radially constant extension in an
adapted orthonormal frame. This uses no boundary integration. -/
theorem sphereDivergenceInFrame_reillyField {d : ℕ} (e : Fin d → V)
    {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 3 f x) (he : Orthonormal ℝ (Fin.cons x e))
    (hE : ∀ᶠ y in 𝓝 x, fderiv ℝ f y y = 0) :
    sphereDivergenceInFrame e (sphereReillyField (Fin.cons x e) f) x =
      (sphericalFrameLaplacian e f x) ^ 2 - frameHessianSquared e f x -
        2 * ((d : ℝ) - 1) * frameGradientEnergy e f x := by
  let b : Fin (d + 1) → V := Fin.cons x e
  let L := frameLaplacian b f
  let G := frameGradientEnergy b f
  have hf2 : ContDiffAt ℝ 2 f x := hf.of_le (by norm_num)
  have hG : ContDiffAt ℝ 2 G x := contDiffAt_frameGradientEnergy b hf
  have hL : DifferentiableAt ℝ L x := differentiableAt_frameLaplacian b hf
  have hLval : L x = sphericalFrameLaplacian e f x := by
    have hE0 : ∀ᶠ y in 𝓝 x, fderiv ℝ f y y = (0 : ℝ) * f y :=
      hE.mono fun _ hy => by rw [zero_mul, hy]
    rw [sphericalFrameLaplacian_eq_of_euler e hf2 0 hE0]
    change L x = L x - _ * fderiv ℝ f x x
    rw [hE.self_of_nhds, mul_zero, sub_zero]
  have hBochner :
      sphericalFrameLaplacian e G x = frameHessianSquared e f x +
        (∑ i, directionalDerivative f (e i) x * directionalDerivative L (e i) x) +
          2 * ((d : ℝ) - 1) * frameGradientEnergy e f x :=
    sphericalFrameBochner_of_rayConstant e hf hE
  have hW : DifferentiableAt ℝ (fun y => L y • sphereProjectedGradient f y) x :=
    (hL.hasFDerivAt.smul (hasFDerivAt_sphereProjectedGradient hf2)).differentiableAt
  have hZ := (hasFDerivAt_sphereProjectedGradient hG).differentiableAt
  change sphereDivergenceInFrame e
    (fun y => L y • sphereProjectedGradient f y - sphereProjectedGradient G y) x = _
  rw [sphereDivergenceInFrame_sub e hW hZ,
    sphereDivergenceInFrame_smul_gradient e hL hf2 he,
    sphereDivergenceInFrame_gradient e hG he, hLval, hBochner]
  have hsum : (∑ i, directionalDerivative L (e i) x * directionalDerivative f (e i) x) =
      ∑ i, directionalDerivative f (e i) x * directionalDerivative L (e i) x :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hsum]
  ring

theorem sphereProjectedGradient_eq_gradient_of_radialDerivative_eq_zero
    {f : V → ℝ} {x : V} (h0 : fderiv ℝ f x x = 0) :
    sphereProjectedGradient f x = gradient f x := by
  apply roundProjection_of_tangent
  rw [inner_gradient_left, h0]

/-- Taking the derivative of the half-gradient norm contracts the Hessian with the
gradient. The basis expansion makes the contraction independent of the frame. -/
theorem directionalDerivative_frameGradientEnergy_eq_grad_hessian
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    {f : V → ℝ} {x : V} (hf : ContDiffAt ℝ 2 f x) (v : V) :
    directionalDerivative (frameGradientEnergy b f) v x =
      fderiv ℝ (fderiv ℝ f) x (gradient f x) v := by
  have h := congrArg (fun w => fderiv ℝ (fderiv ℝ f) x v w)
    (b.sum_repr' (gradient f x))
  have htrace : (∑ i, directionalDerivative f (b i) x *
      fderiv ℝ (fderiv ℝ f) x v (b i)) =
        fderiv ℝ (fderiv ℝ f) x v (gradient f x) := by
    rw [← h]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (gradient f x) (b i), inner_gradient_left]
    rfl
  rw [directionalDerivative_frameGradientEnergy b hf]
  simp_rw [directionalDerivative_eq_second hf]
  exact htrace.trans (hf.isSymmSndFDerivAt (by simp) v (gradient f x))

/-- The flux vector in the divergence calculation has the expected boundary normal pairing. -/
theorem inner_sphereReillyField_of_tangent {d : ℕ} (b : OrthonormalBasis (Fin (d + 1)) ℝ V)
    {f : V → ℝ} {x v : V} (hf : ContDiffAt ℝ 2 f x) (hv : ⟪x, v⟫_ℝ = 0)
    (h0 : fderiv ℝ f x x = 0) :
    ⟪sphereReillyField b f x, v⟫_ℝ =
      frameLaplacian b f x * fderiv ℝ f x v -
        fderiv ℝ (fderiv ℝ f) x (sphereProjectedGradient f x) v := by
  unfold sphereReillyField
  rw [inner_sub_left, real_inner_smul_left, sphereProjectedGradient_inner_of_tangent f hv,
    sphereProjectedGradient_inner_of_tangent (frameGradientEnergy b f) hv,
    sphereProjectedGradient_eq_gradient_of_radialDerivative_eq_zero h0]
  change _ - directionalDerivative (frameGradientEnergy b f) v x = _
  rw [directionalDerivative_frameGradientEnergy_eq_grad_hessian b hf v]

end

end YauGap.Geometry
