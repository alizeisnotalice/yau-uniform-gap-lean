module

public import YauGap.Sampling.VolumeMinimalChord
public import YauGap.Sampling.VolumeSpectralGenerator
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

namespace YauGap.Sampling

open Filter Function MeasureTheory Set YauGap.Resolvent
open scoped BigOperators ContDiff Gradient InnerProductSpace Topology

variable {n : ℕ} {M : Set (E (n + 2))}

private theorem surfaceGradient_volume_product
    (f g : E (n + 2) → ℝ) (x : E (n + 2)) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    surfaceGradient M (fun y => f y * g y) x =
      f x • surfaceGradient M g x + g x • surfaceGradient M f x := by
  unfold surfaceGradient
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_gradient_left, inner_gradient_left]
  have h := hf.hasFDerivAt.mul hg.hasFDerivAt
  change (fderiv ℝ (f * g) x) v = _
  rw [h.fderiv]
  rfl

/-- Every ambient smooth profile has a smooth ambient representative
of its actual squared tangential gradient on the hypersurface. -/
theorem exists_volumeGradientSquare_representative (hM : Hypersurface M)
    (q : E (n + 2) → ℝ) (hq : ContDiff ℝ ∞ q) :
    ∃ G : E (n + 2) → ℝ, ContDiff ℝ ∞ G ∧ EqOn G (fun x => ‖surfaceGradient M q x‖ ^ 2) M := by
  choose a ha h_eq using fun i : Fin (n + 2) => Green.exists_extension hM
    (Green.smoothAlong_gradient_component M hq (Geometry.coordinateVector i))
  let G (x : E (n + 2)) := ∑ i, (a i x) ^ 2
  refine ⟨G, ContDiff.sum (fun i _ => (ha i).pow 2), ?_⟩
  intro x hx
  let v := surfaceGradient M q x
  change (∑ i, (a i x) ^ 2) = ‖v‖ ^ 2
  have h_basis := (EuclideanSpace.basisFun (Fin (n + 2)) ℝ).sum_inner_mul_inner v v
  rw [real_inner_self_eq_norm_sq] at h_basis
  rw [← h_basis]
  apply Finset.sum_congr rfl
  intro i _
  rw [h_eq i hx]
  change ⟪Geometry.coordinateVector i, v⟫_ℝ ^ 2 =
    ⟪v, Geometry.coordinateVector i⟫_ℝ * ⟪Geometry.coordinateVector i, v⟫_ℝ
  rw [real_inner_comm v (Geometry.coordinateVector i), pow_two]

/-- The exact weak chain rule for the intrinsic heat generator. The
proof uses Green's identity and the ordinary first-order chain and
product rules. -/
theorem volumeWeakHeatGenerator_comp_scalar (hM : Hypersurface M)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (q L G : E (n + 2) → ℝ)
    (hq : ContDiff ℝ ∞ q) (hL : ContDiff ℝ ∞ L) (hΔ : Green.IsLaplacian M q L)
    (hG : ContDiff ℝ ∞ G) (h_eq : EqOn G (fun x => ‖surfaceGradient M q x‖ ^ 2) M) :
    let f := φ ∘ q
    let F (x : E (n + 2)) := deriv φ (q x) * L x + deriv (deriv φ) (q x) * G x
    ∃ (hf : ContDiff ℝ ∞ f) (hF : ContDiff ℝ ∞ F),
      VolumeWeakHeatGenerator hM (surfaceL2 hM f hf.continuous) (surfaceL2 hM F hF.continuous) := by
  let f := φ ∘ q
  let φ' := deriv φ
  let φ'' := deriv φ'
  let d := φ' ∘ q
  let D := φ'' ∘ q
  let F (x : E (n + 2)) := d x * L x + D x * G x
  have hφ' : ContDiff ℝ ∞ φ' := (contDiff_infty_iff_deriv.mp hφ).2
  have hφ'' : ContDiff ℝ ∞ φ'' := (contDiff_infty_iff_deriv.mp hφ').2
  have hf : ContDiff ℝ ∞ f := hφ.comp hq
  have hd : ContDiff ℝ ∞ d := hφ'.comp hq
  have hD : ContDiff ℝ ∞ D := hφ''.comp hq
  have hF : ContDiff ℝ ∞ F := (hd.mul hL).add (hD.mul hG)
  refine ⟨hf, hF, smoothGraphVector hM f hf, rfl, ?_⟩
  have h_d (x : E (n + 2)) : surfaceGradient M d x = D x • surfaceGradient M q x :=
    surfaceGradient_volume_comp_scalar φ' q x (hφ'.differentiable (by simp) (q x))
      (hq.differentiable (by simp) x)
  have h_f (x : E (n + 2)) : surfaceGradient M f x = d x • surfaceGradient M q x :=
    surfaceGradient_volume_comp_scalar φ q x (hφ.differentiable (by simp) (q x))
      (hq.differentiable (by simp) x)
  have h_on : ∀ᵐ x ∂surfaceMeasure M, x ∈ M := ae_restrict_mem hM.1.measurableSet
  have h_test (g : E (n + 2) → ℝ) (hg : ContDiff ℝ ∞ g) :
      ⟪surfaceGradientL2 hM f (hf.of_le (by simp)), surfaceGradientL2 hM g (hg.of_le (by simp))⟫_ℝ =
        -⟪surfaceL2 hM F hF.continuous, surfaceL2 hM g hg.continuous⟫_ℝ := by
    have h_green := Green.green_first hM hq hL.continuous.continuousOn hΔ (hg.mul hd)
    let B (x : E (n + 2)) := g x * (D x * G x)
    let C (x : E (n + 2)) := g x * (d x * L x)
    have h_B : Integrable B (surfaceMeasure M) :=
      surface_integrable_of_continuousOn hM (hg.continuous.mul (hD.continuous.mul hG.continuous)).continuousOn
    have h_C : Integrable C (surfaceMeasure M) :=
      surface_integrable_of_continuousOn hM (hg.continuous.mul (hd.continuous.mul hL.continuous)).continuousOn
    have h_int : Integrable (fun x => ⟪surfaceGradient M f x, surfaceGradient M g x⟫_ℝ)
        (surfaceMeasure M) := integrable_surfaceGradient_inner hM (hf.of_le (by simp)) (hg.of_le (by simp))
    have h_left : dirichletForm M q (fun x => g x * d x) =
        dirichletForm M f g + ∫ x, B x ∂surfaceMeasure M := by
      unfold dirichletForm
      rw [← integral_add h_int h_B]
      apply integral_congr_ae
      filter_upwards [h_on] with x hx
      rw [surfaceGradient_volume_product g d x ((hg.differentiable (by simp)) x)
        ((hd.differentiable (by simp)) x), h_d, h_f, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hxG : G x = ‖surfaceGradient M q x‖ ^ 2 := h_eq hx
      rw [← hxG]
      dsimp [B]
      ring
    rw [h_left] at h_green
    rw [inner_surfaceGradientL2, inner_surfaceL2]
    have h_right : surfaceInner M F g = (∫ x, C x ∂surfaceMeasure M) + ∫ x, B x ∂surfaceMeasure M := by
      unfold surfaceInner
      rw [← integral_add h_C h_B]
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by dsimp [F, C, B]; ring)
    rw [h_right]
    change dirichletForm M f g + (∫ x, B x ∂surfaceMeasure M) =
      -(∫ x, (g x * d x) * L x ∂surfaceMeasure M) at h_green
    have h_Ceq : (∫ x, (g x * d x) * L x ∂surfaceMeasure M) = ∫ x, C x ∂surfaceMeasure M := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by dsimp [C]; ring)
    rw [h_Ceq] at h_green
    linarith only [h_green]
  intro p
  obtain ⟨g, hg, h_val, h_grad⟩ := graph_approximation hM p
  have h_A := (tendsto_const_nhds (x := surfaceGradientL2 hM f (hf.of_le (by simp)))).inner (𝕜 := ℝ) h_grad
  have h_B := ((tendsto_const_nhds (x := surfaceL2 hM F hF.continuous)).inner
    (𝕜 := ℝ) h_val).neg
  exact tendsto_nhds_unique h_A (h_B.congr (fun j => (h_test (g j) (hg j)).symm))

end YauGap.Sampling
