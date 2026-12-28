module

public import YauGap.Green.Gradient
public import YauGap.Green.Euclidean
public import YauGap.Geometry.ReillyChartDivergence

/-! # Divergence form of the induced Laplace–Beltrami operator -/

@[expose] public noncomputable section

namespace YauGap.Green

open Geometry Filter Function Set
open scoped Topology ContDiff InnerProductSpace

variable {n : ℕ} {U : Set (E n)} {M : Set (E (n+2))} {X : E n → E (n+2)}
  {u : E n} {f : E (n+2) → ℝ}

/-- Ambient realization of the tangent gradient along a parametrization. -/
def gradAlong (X : E n → E (n+2)) (f : E (n+2) → ℝ) (u : E n) : E (n+2) :=
  fderiv ℝ X u (gradCoeffs X f u)

theorem smooth_gradAlong (h : Patch M U X) (hu : u ∈ U) (hf : ContDiff ℝ ∞ f) :
    ContDiffAt ℝ ∞ (gradAlong X f) u := by
  have hX := h.2.1.contDiffAt (h.1.mem_nhds hu)
  exact (hX.fderiv_right (by simp)).clm_apply (smooth_gradCoeffs h hu hf)

theorem inner_gradAlong (h : Patch M U X) (hu : u ∈ U) (hf : ContDiff ℝ ∞ f)
    (w : E (n+2)) :
    ⟪gradAlong X f u, w⟫_ℝ = fderiv ℝ (f ∘ X) u (tangentCoordinate X u w) := by
  have hd := hf.differentiable (by simp) (X u)
  rw [← inner_surfaceGradient_chartDiff h hu hd, fderiv_tangentCoordinate,
    ← push_gradCoeffs h hu hd, tangentProjection,
    ← Submodule.inner_starProjection_left_eq_right]
  change _ = ⟪tangentProjection X u (fderiv ℝ X u _), w⟫_ℝ
  rw [tangentProjection_tangent]
  rfl

/-- Differentiate the identity between the metric dual and the differential. -/
theorem derivative_inner_gradAlong (h : Patch M U X) (hu : u ∈ U) (hf : ContDiff ℝ ∞ f)
    (v w : E n) :
    ⟪fderiv ℝ (gradAlong X f) u v, fderiv ℝ X u w⟫_ℝ =
      localSecond (f ∘ X) u v w - ⟪gradAlong X f u, localSecond X u v w⟫_ℝ := by
  have heq : (fun y => ⟪gradAlong X f y, fderiv ℝ X y w⟫_ℝ) =ᶠ[𝓝 u]
      fun y => fderiv ℝ (f ∘ X) y w := by
    filter_upwards [h.1.mem_nhds hu] with y hy
    have hd := hf.differentiable (by simp) (X y)
    rw [gradAlong, push_gradCoeffs h hy hd, inner_surfaceGradient_chartDiff h hy hd]
  have hX := h.2.1.contDiffAt (h.1.mem_nhds hu)
  have hF := (hf.comp_contDiffOn h.2.1).contDiffAt (h.1.mem_nhds hu)
  have hdX := (hX.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have hdF := (hF.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have hw := hasFDerivAt_const (𝕜 := ℝ) w u
  have hp := ((smooth_gradAlong h hu hf).differentiableAt (by simp)).hasFDerivAt.inner ℝ
    (hdX.hasFDerivAt.clm_apply hw)
  have hq := hdF.hasFDerivAt.clm_apply hw
  have he := congrArg (fun L : E n →L[ℝ] ℝ => L v)
    (hp.fderiv.symm.trans ((heq.fderiv_eq (𝕜 := ℝ)).trans hq.fderiv))
  change ⟪gradAlong X f u, fderiv ℝ X u 0 + localSecond X u v w⟫_ℝ +
      ⟪fderiv ℝ (gradAlong X f) u v, fderiv ℝ X u w⟫_ℝ =
    fderiv ℝ (f ∘ X) u 0 + localSecond (f ∘ X) u v w at he
  simp only [map_zero, zero_add] at he
  exact eq_sub_of_add_eq (by rw [add_comm, he])


theorem chartDivergence_gradAlong (h : Patch M U X) (hu : u ∈ U)
    (hf : ContDiff ℝ ∞ f) :
    chartDivergence X (gradAlong X f) u = localLaplacian X (f ∘ X) u := by
  let T := fun (i j : Fin n) => localSecond X u (coordinateVector i) (coordinateVector j)
  let L := (innerSL ℝ (gradAlong X f u)).toLinearMap
  unfold chartDivergence
  simp_rw [derivative_inner_gradAlong h hu hf, metricTrace_sub]
  apply congrArg (fun a => metricTrace (localGram X u) (fun i j =>
    localSecond (f ∘ X) u (coordinateVector i) (coordinateVector j)) - a)
  exact (map_metricTrace L (localGram X u) T).symm.trans (inner_gradAlong h hu hf _)

/-- Intrinsic Laplacian in Euclidean divergence form, including the volume density. -/
theorem divergence_weighted_gradient (h : Patch M U X) (hu : u ∈ U)
    (hf : ContDiff ℝ ∞ f) :
    euclideanDivergence (fun y => Area.jacobian X y • gradCoeffs X f y) u =
      Area.jacobian X u * localLaplacian X (f ∘ X) u := by
  rw [← chartDivergence_gradAlong h hu hf]
  exact (chartJacobian_mul_chartDivergence_pushforward
    ((h.2.1.contDiffAt (h.1.mem_nhds hu)).of_le (by simp))
    ((smooth_gradCoeffs h hu hf).differentiableAt (by simp)) (h.2.2.1 u hu)).symm

end YauGap.Green
