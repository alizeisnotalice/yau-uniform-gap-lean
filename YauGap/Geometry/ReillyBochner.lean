module

public import YauGap.Geometry.RoundSphere
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace Topology
open Filter Function

namespace YauGap.Geometry

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiation in a fixed affine direction. -/
def directionalDerivative (f : F → ℝ) (u : F) (x : F) : ℝ :=
  fderiv ℝ f x u

theorem contDiffAt_directionalDerivative {f : F → ℝ} {x : F} {k l : ℕ∞ω}
    (hf : ContDiffAt ℝ l f x) (hkl : k + 1 ≤ l) (u : F) :
    ContDiffAt ℝ k (directionalDerivative f u) x :=
  (ContinuousLinearMap.apply ℝ ℝ u).contDiff.contDiffAt.comp x (hf.fderiv_right hkl)

theorem directionalDerivative_eq_second {f : F → ℝ} {x : F} (hf : ContDiffAt ℝ 2 f x)
    (u v : F) :
    directionalDerivative (directionalDerivative f v) u x = fderiv ℝ (fderiv ℝ f) x u v := by
  have hff := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hd := hff.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)
  have hh := congrArg (fun L : F →L[ℝ] ℝ => L u) hd.fderiv
  change directionalDerivative (directionalDerivative f v) u x =
    fderiv ℝ f x 0 + fderiv ℝ (fderiv ℝ f) x u v at hh
  simpa only [map_zero, zero_add] using hh

theorem directionalDerivative_comm {f : F → ℝ} {x : F} (hf : ContDiffAt ℝ 2 f x)
    (u v : F) :
    directionalDerivative (directionalDerivative f v) u x =
      directionalDerivative (directionalDerivative f u) v x := by
  rw [directionalDerivative_eq_second hf, directionalDerivative_eq_second hf]
  exact hf.isSymmSndFDerivAt (by simp) u v

/-- Differentiating the Euler equation gives the radial Hessian of a locally homogeneous
extension. This uses the equation on a neighbourhood of the point. -/
theorem radialHessian_of_euler {f : F → ℝ} {x : F} (hf : ContDiffAt ℝ 2 f x) (k : ℝ)
    (hE : ∀ᶠ y in 𝓝 x, fderiv ℝ f y y = k * f y) (u : F) :
    fderiv ℝ (fderiv ℝ f) x u x = (k - 1) * fderiv ℝ f x u := by
  have hfd := hf.differentiableAt (by norm_num)
  have hff := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hL := hff.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)
  have hR := (hfd.hasFDerivAt.const_mul k).congr_of_eventuallyEq hE
  have h := congrArg (fun L : F →L[ℝ] ℝ => L u) (hL.fderiv.symm.trans hR.fderiv)
  change fderiv ℝ f x u + fderiv ℝ (fderiv ℝ f) x u x = k * fderiv ℝ f x u at h
  linarith

/-- Half the squared first-derivative norm when the frame is orthonormal. -/
def frameGradientEnergy {ι : Type*} [Fintype ι] (e : ι → F) (f : F → ℝ) (x : F) : ℝ :=
  ∑ i, (1 / 2 : ℝ) * (directionalDerivative f (e i) x * directionalDerivative f (e i) x)

theorem directionalDerivative_frameGradientEnergy {ι : Type*} [Fintype ι] (e : ι → F)
    {f : F → ℝ} {x : F} (hf : ContDiffAt ℝ 2 f x) (u : F) :
    directionalDerivative (frameGradientEnergy e f) u x =
      ∑ i, directionalDerivative f (e i) x *
        directionalDerivative (directionalDerivative f (e i)) u x := by
  have hpd (i : ι) : DifferentiableAt ℝ (directionalDerivative f (e i)) x :=
    (contDiffAt_directionalDerivative hf (k := 1) (by norm_num) (e i)).differentiableAt_one
  have hd (i : ι) :
      DifferentiableAt ℝ (fun y =>
        (1 / 2 : ℝ) * (directionalDerivative f (e i) y * directionalDerivative f (e i) y)) x :=
    (((hpd i).hasFDerivAt.mul (hpd i).hasFDerivAt).const_mul (1 / 2)).differentiableAt
  change fderiv ℝ (fun y => ∑ i,
    (1 / 2 : ℝ) * (directionalDerivative f (e i) y * directionalDerivative f (e i) y)) x u = _
  rw [fderiv_fun_sum (fun i _ => hd i), sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg (fun L : F →L[ℝ] ℝ => L u)
    (((hpd i).hasFDerivAt.mul (hpd i).hasFDerivAt).const_mul (1 / 2)).fderiv
  change fderiv ℝ (fun y => (1 / 2 : ℝ) *
    (directionalDerivative f (e i) y * directionalDerivative f (e i) y)) x u = (1 / 2 : ℝ) *
    ((directionalDerivative f (e i) x *
        directionalDerivative (directionalDerivative f (e i)) u x) +
      directionalDerivative f (e i) x *
        directionalDerivative (directionalDerivative f (e i)) u x) at h
  rw [h]
  ring

/-- The squared-gradient energy of a radially constant extension has Euler degree minus two. -/
theorem euler_frameGradientEnergy_of_rayConstant {ι : Type*} [Fintype ι] (e : ι → F)
    {f : F → ℝ} {x : F} (hf : ContDiffAt ℝ 2 f x)
    (hE : ∀ᶠ y in 𝓝 x, fderiv ℝ f y y = 0) :
    fderiv ℝ (frameGradientEnergy e f) x x = -2 * frameGradientEnergy e f x := by
  change directionalDerivative (frameGradientEnergy e f) x x = _
  rw [directionalDerivative_frameGradientEnergy e hf]
  have h (i : ι) : directionalDerivative (directionalDerivative f (e i)) x x =
      -directionalDerivative f (e i) x := by
    rw [directionalDerivative_comm hf, directionalDerivative_eq_second hf]
    have h0 : ∀ᶠ y in 𝓝 x, fderiv ℝ f y y = (0 : ℝ) * f y :=
      hE.mono fun y hy => by rw [zero_mul, hy]
    have hh := radialHessian_of_euler hf 0 h0 (e i)
    simpa [directionalDerivative] using hh
  simp_rw [h, frameGradientEnergy, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem directionalDerivative_congr {f g : F → ℝ} {x : F}
    (h : f =ᶠ[𝓝 x] g) (u : F) :
    directionalDerivative f u x = directionalDerivative g u x :=
  congrArg (fun L : F →L[ℝ] ℝ => L u) (h.fderiv_eq (𝕜 := ℝ))

theorem directionalDerivative_sum {ι : Type*} [Fintype ι] {g : ι → F → ℝ} {x : F}
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (u : F) :
    directionalDerivative (fun y => ∑ i, g i y) u x =
      ∑ i, directionalDerivative (g i) u x := by
  unfold directionalDerivative
  rw [fderiv_fun_sum (fun i _ => hg i), sum_apply]

theorem directionalDerivative_mul {g h : F → ℝ} {x : F}
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) (u : F) :
    directionalDerivative (fun y => g y * h y) u x =
      g x * directionalDerivative h u x + h x * directionalDerivative g u x := by
  have hd := congrArg (fun L : F →L[ℝ] ℝ => L u) (hg.hasFDerivAt.mul hh.hasFDerivAt).fderiv
  exact hd

/-- Commutation of a constant direction with the repeated derivative in another direction. -/
theorem directionalDerivative_comm_square {f : F → ℝ} {x : F} (hf : ContDiffAt ℝ 3 f x)
    (u v : F) :
    directionalDerivative (directionalDerivative (directionalDerivative f v) u) u x =
      directionalDerivative (directionalDerivative (directionalDerivative f u) u) v x := by
  have hc : directionalDerivative (directionalDerivative f v) u =ᶠ[𝓝 x]
      directionalDerivative (directionalDerivative f u) v :=
    (hf.eventually (by decide)).mono fun _ hy =>
      directionalDerivative_comm (hy.of_le (by norm_num)) u v
  rw [directionalDerivative_congr hc u]
  exact directionalDerivative_comm
    (contDiffAt_directionalDerivative hf (k := 2) (by norm_num) u) u v

/-- The constant-frame Laplacian, equal to the Euclidean Laplacian in an orthonormal basis. -/
def frameLaplacian {ι : Type*} [Fintype ι] (e : ι → F) (f : F → ℝ) (x : F) : ℝ :=
  ∑ j, directionalDerivative (directionalDerivative f (e j)) (e j) x

/-- The squared Hessian norm when the frame is orthonormal. -/
def frameHessianSquared {ι : Type*} [Fintype ι] (e : ι → F) (f : F → ℝ) (x : F) : ℝ :=
  ∑ j, ∑ i, (directionalDerivative (directionalDerivative f (e i)) (e j) x) ^ 2

/-- Direct Euclidean Bochner identity in a constant frame. In an orthonormal basis,
the two terms on the right are the Hessian norm and the gradient–Laplacian pairing. -/
theorem frameLaplacian_frameGradientEnergy {ι : Type*} [Fintype ι] (e : ι → F)
    {f : F → ℝ} {x : F} (hf : ContDiffAt ℝ 3 f x) :
    frameLaplacian e (frameGradientEnergy e f) x =
      frameHessianSquared e f x +
        ∑ i, directionalDerivative f (e i) x *
          directionalDerivative (frameLaplacian e f) (e i) x := by
  let p (i : ι) := directionalDerivative f (e i)
  let q (i j : ι) := directionalDerivative (p i) (e j)
  have hp (i : ι) : ContDiffAt ℝ 2 (p i) x :=
    contDiffAt_directionalDerivative hf (by norm_num) (e i)
  have hpd (i : ι) : DifferentiableAt ℝ (p i) x := (hp i).differentiableAt (by norm_num)
  have hq (i j : ι) : DifferentiableAt ℝ (q i j) x :=
    (contDiffAt_directionalDerivative (hp i) (k := 1) (by norm_num) (e j)).differentiableAt_one
  have hstep (j : ι) :
      directionalDerivative (directionalDerivative (frameGradientEnergy e f) (e j)) (e j) x =
        ∑ i, (p i x * directionalDerivative (q i j) (e j) x + (q i j x) ^ 2) := by
    have hnear : directionalDerivative (frameGradientEnergy e f) (e j) =ᶠ[𝓝 x]
        fun y => ∑ i, p i y * q i j y :=
      (hf.eventually (by decide)).mono fun _ hy =>
        directionalDerivative_frameGradientEnergy e (hy.of_le (by norm_num)) (e j)
    rw [directionalDerivative_congr hnear (e j)]
    rw [directionalDerivative_sum (g := fun i y => p i y * q i j y)
      (fun i => (hpd i).mul (hq i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [directionalDerivative_mul (hpd i) (hq i j)]
    change p i x * directionalDerivative (q i j) (e j) x +
      q i j x * q i j x = _
    rw [pow_two]
  have hthird (i : ι) : ∑ j, directionalDerivative (q i j) (e j) x =
      directionalDerivative (frameLaplacian e f) (e i) x := by
    unfold frameLaplacian
    rw [directionalDerivative_sum (fun j => hq j j)]
    exact Finset.sum_congr rfl fun j _ => directionalDerivative_comm_square hf (e j) (e i)
  calc
    frameLaplacian e (frameGradientEnergy e f) x =
        ∑ j, ∑ i, (p i x * directionalDerivative (q i j) (e j) x + (q i j x) ^ 2) :=
      Finset.sum_congr rfl fun j _ => hstep j
    _ = frameHessianSquared e f x +
          ∑ j, ∑ i, p i x * directionalDerivative (q i j) (e j) x := by
      simp_rw [Finset.sum_add_distrib, frameHessianSquared]
      exact add_comm _ _
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hthird]
      rfl

/-- Tangential trace with the unit sphere's radial correction, for a tangent
orthonormal frame `e` at the unit vector `x`. -/
def sphericalFrameLaplacian {d : ℕ} (e : Fin d → F) (f : F → ℝ) (x : F) : ℝ :=
  frameLaplacian e f x - (d : ℝ) * directionalDerivative f x x

theorem sphericalFrameLaplacian_eq_of_euler {d : ℕ} (e : Fin d → F)
    {f : F → ℝ} {x : F} (hf : ContDiffAt ℝ 2 f x) (k : ℝ)
    (hE : ∀ᶠ y in 𝓝 x, fderiv ℝ f y y = k * f y) :
    sphericalFrameLaplacian e f x =
      frameLaplacian (Fin.cons x e) f x -
        ((d : ℝ) + k - 1) * directionalDerivative f x x := by
  have hsplit : frameLaplacian (Fin.cons x e) f x =
      directionalDerivative (directionalDerivative f x) x x + frameLaplacian e f x := by
    simp [frameLaplacian, Fin.sum_univ_succ]
  rw [sphericalFrameLaplacian, hsplit, directionalDerivative_eq_second hf,
    radialHessian_of_euler hf k hE]
  change frameLaplacian e f x - (d : ℝ) * fderiv ℝ f x x =
    (k - 1) * fderiv ℝ f x x + frameLaplacian e f x -
      ((d : ℝ) + k - 1) * fderiv ℝ f x x
  ring

theorem frameGradientEnergy_cons_of_rayConstant {d : ℕ} (e : Fin d → F)
    {f : F → ℝ} {x : F} (h0 : directionalDerivative f x x = 0) :
    frameGradientEnergy (Fin.cons x e) f x = frameGradientEnergy e f x := by
  simp [frameGradientEnergy, Fin.sum_univ_succ, h0]

theorem frameHessianSquared_cons_of_rayConstant {d : ℕ} (e : Fin d → F)
    {f : F → ℝ} {x : F} (hf : ContDiffAt ℝ 2 f x)
    (hE : ∀ᶠ y in 𝓝 x, fderiv ℝ f y y = 0) :
    frameHessianSquared (Fin.cons x e) f x =
      frameHessianSquared e f x + 4 * frameGradientEnergy e f x := by
  have h0 : directionalDerivative f x x = 0 := hE.self_of_nhds
  have hrad (u : F) : directionalDerivative (directionalDerivative f x) u x =
      -directionalDerivative f u x := by
    rw [directionalDerivative_eq_second hf]
    have hE0 : ∀ᶠ y in 𝓝 x, fderiv ℝ f y y = (0 : ℝ) * f y :=
      hE.mono fun _ hy => by rw [zero_mul, hy]
    simpa [directionalDerivative] using radialHessian_of_euler hf 0 hE0 u
  have hrad' (u : F) : directionalDerivative (directionalDerivative f u) x x =
      -directionalDerivative f u x :=
    (directionalDerivative_comm hf x u).trans (hrad u)
  have hE4 : 4 * frameGradientEnergy e f x =
      (∑ i, (directionalDerivative f (e i) x) ^ 2) +
        ∑ i, (directionalDerivative f (e i) x) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    unfold frameGradientEnergy
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hE4]
  simp only [frameHessianSquared, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    hrad, hrad', h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    neg_sq, Finset.sum_add_distrib]
  ring

theorem contDiffAt_frameGradientEnergy {ι : Type*} [Fintype ι] (e : ι → F)
    {f : F → ℝ} {x : F} (hf : ContDiffAt ℝ 3 f x) :
    ContDiffAt ℝ 2 (frameGradientEnergy e f) x := by
  unfold frameGradientEnergy
  apply ContDiffAt.sum
  intro i _
  have he := contDiffAt_directionalDerivative hf (k := 2) (by norm_num) (e i)
  exact contDiffAt_const.mul (he.mul he)

/-- Pointwise spherical Bochner identity through a radially constant Euclidean extension.
The frame `Fin.cons x e` is held constant for differentiating the ambient Laplacian.
For an orthonormal tangent basis `e`, the last term is the Ricci contribution. -/
theorem sphericalFrameBochner_of_rayConstant {d : ℕ} (e : Fin d → F)
    {f : F → ℝ} {x : F} (hf : ContDiffAt ℝ 3 f x)
    (hE : ∀ᶠ y in 𝓝 x, fderiv ℝ f y y = 0) :
    sphericalFrameLaplacian e (frameGradientEnergy (Fin.cons x e) f) x =
      frameHessianSquared e f x +
        (∑ i, directionalDerivative f (e i) x *
          directionalDerivative (frameLaplacian (Fin.cons x e) f) (e i) x) +
        2 * ((d : ℝ) - 1) * frameGradientEnergy e f x := by
  let b : Fin (d + 1) → F := Fin.cons x e
  let G := frameGradientEnergy b f
  have hf2 : ContDiffAt ℝ 2 f x := hf.of_le (by norm_num)
  have hG : ContDiffAt ℝ 2 G x := contDiffAt_frameGradientEnergy b hf
  have hGEuler : ∀ᶠ y in 𝓝 x, fderiv ℝ G y y = (-2 : ℝ) * G y := by
    filter_upwards [hf2.eventually (by decide), hE.eventually_nhds] with y hy hyE
    exact euler_frameGradientEnergy_of_rayConstant b hy hyE
  have h0 : directionalDerivative f x x = 0 := hE.self_of_nhds
  have hG0 : directionalDerivative G x x = -2 * G x := hGEuler.self_of_nhds
  have hGval : G x = frameGradientEnergy e f x := frameGradientEnergy_cons_of_rayConstant e h0
  change sphericalFrameLaplacian e G x = _
  rw [sphericalFrameLaplacian_eq_of_euler e hG (-2) hGEuler, hG0, hGval]
  change frameLaplacian b G x - _ = _
  rw [frameLaplacian_frameGradientEnergy b hf]
  change frameHessianSquared (Fin.cons x e) f x + _ - _ = _
  rw [frameHessianSquared_cons_of_rayConstant e hf2 hE]
  simp only [b, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, h0, zero_mul, zero_add]
  ring

section OrthonormalFrame

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Trace of the projected second derivative in a tangent frame. -/
def sphericalHessianTrace {d : ℕ} (e : Fin d → V) (f : V → ℝ) (x : V) : ℝ :=
  ∑ i, (fderiv ℝ (fderiv ℝ f) x (e i) (e i) -
    fderiv ℝ f x x * ⟪e i, e i⟫_ℝ)

theorem sphericalHessianTrace_eq_sphericalFrameLaplacian {d : ℕ} (e : Fin d → V)
    {x : V} {f : V → ℝ} (he : Orthonormal ℝ (Fin.cons x e)) (hf : ContDiffAt ℝ 2 f x) :
    sphericalHessianTrace e f x = sphericalFrameLaplacian e f x := by
  have he1 (i : Fin d) : ⟪e i, e i⟫_ℝ = 1 := by
    have hi : ‖e i‖ = 1 := he.norm_eq_one i.succ
    rw [real_inner_self_eq_norm_sq, hi, one_pow]
  unfold sphericalHessianTrace sphericalFrameLaplacian frameLaplacian
  simp_rw [he1, mul_one, ← directionalDerivative_eq_second hf]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

end OrthonormalFrame

end

end YauGap.Geometry
