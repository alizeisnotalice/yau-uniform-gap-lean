module

public import YauGap.Area.Integral
public import YauGap.Geometry.ReillyNormal
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # The intrinsic gradient as a smooth pushforward -/

@[expose] public noncomputable section

namespace YauGap.Green

open Geometry Filter Function Set
open scoped Topology ContDiff Matrix InnerProductSpace

variable {n : ℕ} {U : Set (E n)} {M : Set (E (n+2))} {X : E n → E (n+2)}
  {u : E n} {f : E (n+2) → ℝ}

theorem smooth_metric_entry (h : Patch M U X) (hu : u ∈ U) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun y => metric X y i j) u := by
  have hX := h.2.1.contDiffAt (h.1.mem_nhds hu)
  have hv (k : Fin n) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ X y (coordinateVector k)) u :=
    (ContinuousLinearMap.apply ℝ (LocalAmbient n) (coordinateVector k)).contDiff.contDiffAt.comp u
      (hX.fderiv_right (by simp))
  exact (hv i).inner ℝ (hv j)

theorem smooth_jacobian (h : Patch M U X) (hu : u ∈ U) :
    ContDiffAt ℝ ∞ (Area.jacobian X) u :=
  (contDiffAt_det_of_entries (A := metric X) (smooth_metric_entry h hu)).sqrt
    (localGram_det_ne_zero (h.2.2.1 u hu))

theorem smooth_inverse_metric_entry (h : Patch M U X) (hu : u ∈ U) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun y => (metric X y)⁻¹ i j) u :=
  contDiffAt_inverse_entry (A := metric X) (smooth_metric_entry h hu)
    (localGram_det_ne_zero (h.2.2.1 u hu)) i j

/-- Contravariant coordinates of the gradient, calculated from the pullback. -/
def gradCoeffs (X : E n → E (n+2)) (f : E (n+2) → ℝ) (u : E n) : E n :=
  let b := fun i : Fin n => fderiv ℝ (f ∘ X) u (coordinateVector i)
  ∑ i, ((metric X u)⁻¹ *ᵥ b) i • coordinateVector i

theorem smooth_gradCoeffs (h : Patch M U X) (hu : u ∈ U) (hf : ContDiff ℝ ∞ f) :
    ContDiffAt ℝ ∞ (gradCoeffs X f) u := by
  have hF := (hf.comp_contDiffOn h.2.1).contDiffAt (h.1.mem_nhds hu)
  have hb (j : Fin n) :
      ContDiffAt ℝ ∞ (fun y => fderiv ℝ (f ∘ X) y (coordinateVector j)) u :=
    (ContinuousLinearMap.apply ℝ ℝ (coordinateVector j)).contDiff.contDiffAt.comp u
      (hF.fderiv_right (by simp))
  unfold gradCoeffs
  apply ContDiffAt.sum
  intro i _
  have hi : ContDiffAt ℝ ∞ (fun y => ∑ j, (metric X y)⁻¹ i j *
      fderiv ℝ (f ∘ X) y (coordinateVector j)) u :=
    ContDiffAt.sum fun j _ => (smooth_inverse_metric_entry h hu i j).mul (hb j)
  exact hi.smul (contDiffAt_const (c := coordinateVector i))

theorem push_gradCoeffs (h : Patch M U X) (hu : u ∈ U)
    (hf : DifferentiableAt ℝ f (X u)) :
    fderiv ℝ X u (gradCoeffs X f u) = surfaceGradient M f (X u) := by
  have hX := (h.2.1.contDiffAt (h.1.mem_nhds hu)).differentiableAt (by simp)
  have hb : (fun i : Fin n => fderiv ℝ (f ∘ X) u (coordinateVector i)) =
      (fun i => ⟪fderiv ℝ X u (coordinateVector i), gradient f (X u)⟫_ℝ) := by
    funext i
    rw [fderiv_comp u hf hX, ContinuousLinearMap.comp_apply, real_inner_comm, inner_gradient_left]
  rw [surfaceGradient, surfaceTangent_eq_chart h hu]
  change _ = tangentProjection X u (gradient f (X u))
  rw [tangentProjection_eq_gramProjection (h.2.2.1 u hu)]
  simp only [gradCoeffs, map_sum, map_smul, hb]
  rfl

/-- Paired with a second test this gives the gradient pairing in parameters. -/
theorem derivative_gradCoeffs (h : Patch M U X) (hu : u ∈ U)
    (hf : DifferentiableAt ℝ f (X u)) {g : E (n+2) → ℝ}
    (hg : DifferentiableAt ℝ g (X u)) :
    fderiv ℝ (g ∘ X) u (gradCoeffs X f u) =
      ⟪surfaceGradient M f (X u), surfaceGradient M g (X u)⟫_ℝ := by
  rw [← inner_surfaceGradient_chartDiff h hu hg, push_gradCoeffs h hu hf, real_inner_comm]

end YauGap.Green
