module

public import YauGap.Extension.EquatorGradient
public import YauGap.Harmonic.SideLift

/-! # Equator pullbacks of area and Dirichlet forms -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Function
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Extension

open Harmonic Geometry

variable {n : ℕ} {i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2)} {D : Set (E (n+2))}
  {F G : E ((n+1)+2) → ℝ} {f g : E (n+2) → ℝ}

def roundLift (i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2)) (f : E (n+2) → ℝ) :
    E ((n+1)+2) → ℝ := f ∘ i.toContinuousLinearMap.adjoint

theorem smooth_roundLift (i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2)) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (roundLift i f) := hf.comp i.toContinuousLinearMap.adjoint.contDiff

@[simp] theorem roundLift_apply (i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2)) (f : E (n+2) → ℝ)
    (x : E (n+2)) : roundLift i f (i x) = f x := by
  simp only [roundLift, comp_apply, adjoint_isometry_apply]

@[simp] theorem roundLift_comp (i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2)) (f : E (n+2) → ℝ) :
    roundLift i f ∘ i = f := funext (roundLift_apply i f)

theorem equator_mass (hi : i '' unitSphere n = equator (n+1)) (F : E ((n+1)+2) → ℝ) :
    surfaceMass (equator (n+1)) F = ∫ x, (F (i x))^2 ∂sphereVolume n := by
  rw [surfaceMass, ← map_sphereVolume hi, i.isometry.isClosedEmbedding.measurableEmbedding.integral_map]

theorem equator_dirichlet (hi : i '' unitSphere n = equator (n+1))
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    dirichletForm (equator (n+1)) F G =
      ∫ x, ⟪roundGradient (F ∘ i) x, roundGradient (G ∘ i) x⟫_ℝ ∂sphereVolume n := by
  rw [dirichletForm, ← map_sphereVolume hi, i.isometry.isClosedEmbedding.measurableEmbedding.integral_map]
  apply integral_congr_ae
  have hS : ∀ᵐ x ∂sphereVolume n, x ∈ unitSphere n :=
    ae_restrict_mem (isCompact_unitSphere n).measurableSet
  filter_upwards [hS] with x hx
  rw [equator_gradient hi hx (hF.differentiable (by simp) _),
    equator_gradient hi hx (hG.differentiable (by simp) _), i.inner_map_map]

theorem equator_energy (hi : i '' unitSphere n = equator (n+1))
    (hF : ContDiff ℝ ∞ F) :
    dirichletEnergy (equator (n+1)) F =
      ∫ x, ‖roundGradient (F ∘ i) x‖^2 ∂sphereVolume n := by
  simp only [← dirichletForm_self, equator_dirichlet hi hF hF, real_inner_self_eq_norm_sq]

theorem integral_on_side (hD : MeasurableSet D) (P : E (n+2) → ℝ)
    (hs : ∀ x ∈ unitSphere n, x ∉ D → P x = 0) :
    (∫ x, P x ∂sphereVolume n) = ∫ x, P x ∂sideMeasure D := by
  rw [sideMeasure, ← integral_indicator hD]
  apply integral_congr_ae
  have hS : ∀ᵐ x ∂sphereVolume n, x ∈ unitSphere n :=
    ae_restrict_mem (isCompact_unitSphere n).measurableSet
  filter_upwards [hS] with x hx
  by_cases hm : x ∈ D
  · rw [indicator_of_mem hm]
  · rw [indicator_of_notMem hm, hs x hx hm]

theorem supported_side_norm (hi : i '' unitSphere n = equator (n+1))
    (hD : MeasurableSet D) (hf : ContDiff ℝ ∞ f) (hs : sideSupported D f) :
    surfaceMass (equator (n+1)) (roundLift i f) + dirichletEnergy (equator (n+1)) (roundLift i f) =
      ‖sideJetL2 D f hf‖^2 := by
  simp only [equator_mass hi, roundLift_apply, equator_energy hi (smooth_roundLift i hf),
    roundLift_comp, sideJetL2_norm_sq]
  congr 1
  · apply integral_on_side hD
    intro x hx h
    rw [image_eq_zero_of_notMem_tsupport (fun ht => h (hs ⟨ht,hx⟩)), sq, mul_zero]
  · apply integral_on_side hD
    intro x hx h
    rw [roundGradient_eq_zero_of_notMem_tsupport (fun ht => h (hs ⟨ht,hx⟩)), norm_zero, sq, mul_zero]

theorem supported_pair (hi : i '' unitSphere n = equator (n+1))
    (hD : MeasurableSet D) (hf : ContDiff ℝ ∞ f) (hG : ContDiff ℝ ∞ G)
    (hs : sideSupported D (G ∘ i)) :
    dirichletForm (equator (n+1)) (roundLift i f) G =
      ⟪sideGradientL2 D (sideJetL2 D f hf), sideGradientL2 D
        (sideJetL2 D (G ∘ i) (hG.comp i.toContinuousLinearMap.contDiff))⟫_ℝ := by
  rw [equator_dirichlet hi (smooth_roundLift i hf) hG, roundLift_comp, L2.inner_def]
  refine (integral_on_side hD _ ?_).trans ?_
  · intro x hx h
    rw [roundGradient_eq_zero_of_notMem_tsupport (f := G ∘ i) (fun ht => h (hs ⟨ht,hx⟩)),
      inner_zero_right]
  · apply integral_congr_ae
    filter_upwards [sideGradientL2_sideJetL2_ae (D := D) f hf,
      sideGradientL2_sideJetL2_ae (D := D) (G ∘ i) (hG.comp i.toContinuousLinearMap.contDiff)]
      with x hx hy
    rw [hx, hy]

end YauGap.Extension
