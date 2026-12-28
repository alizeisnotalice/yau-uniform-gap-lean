module

public import YauGap.Robin.Interface
public import YauGap.Robin.Form
public import YauGap.Regularity.ChartTest

/-! # The trace of an actual chart test and the local transmission form -/

@[expose] public noncomputable section

open MeasureTheory Filter Function Set Topology Metric
open scoped ContDiff

namespace YauGap.Robin

open Regularity Harmonic Geometry Extension

variable {n : ℕ} {i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2)}
    {M : Set (E (n+2))} {K U : Set (E (n+1))} {X : E (n+1) → E ((n+1)+2)}
    {j : Fin (n+1)} {D : Set (E n)} {φ : E (n+1) → ℝ}
    {G : E ((n+1)+2) → ℝ}

theorem image_wallChart (hplane : ∀ z ∈ U, X z ∈ i '' M ↔ z j = 0)
    (hK : K ⊆ U) (hD : D = coordinateFaceLinear j ⁻¹' K)
    {x : E (n+2)} (hx : x ∈ M) (hx' : i x ∈ X '' K) :
    x ∈ wallChart i X j '' D := by
  obtain ⟨p,hp,hpx⟩ := hx'
  have h0 : p j = 0 := (hplane _ (hK hp)).mp ⟨x,hx,hpx.symm⟩
  refine ⟨(coordinateFaceSplit j p).1,?_,?_⟩
  · rwa [hD, mem_preimage, face_preimage h0]
  · simp only [wallChart, comp_apply, face_preimage h0, hpx, adjoint_isometry_apply]

variable [CompactSpace D]

theorem test_trace (hY : Patch M (coordinateFaceLinear j ⁻¹' U) (wallChart i X j))
    (hplane : ∀ z ∈ U, X z ∈ i '' M ↔ z j = 0) (hK : K ⊆ U)
    (hD : D = coordinateFaceLinear j ⁻¹' K) (hφ : ContDiff ℝ ∞ φ)
    (hG : ContDiff ℝ ∞ G) (he : EqOn (G ∘ X) φ U) :
    valL2 D (φ ∘ coordinateFaceLinear j) =
      valL2 D ((G ∘ i) ∘ wallChart i X j) := by
  have hsub : D ⊆ coordinateFaceLinear j ⁻¹' U := hD ▸ preimage_mono hK
  apply Lp.ext
  filter_upwards [valL2_ae (D := D) (fun _ _ => (hφ.comp (coordinateFaceLinear j).contDiff).contDiffAt),
    valL2_ae (smooth_comp_chart hY hsub (show ContDiff ℝ ∞ (G ∘ i) from hG.comp i.toContinuousLinearMap.contDiff))] with y h₁ h₂
  rw [h₁,h₂]
  simp only [comp_apply, wallChart_lift hplane (hsub y.property)]
  exact (he (hsub y.property)).symm

theorem wall_test_pairing (hM : Hypersurface M) (hi : i '' unitSphere n = equator (n+1))
    (hX : Patch (equator (n+1)) U X) (hplane : ∀ z ∈ U, X z ∈ i '' M ↔ z j = 0)
    (hK : K ⊆ U) (hD : D = coordinateFaceLinear j ⁻¹' K) (hφ : ContDiff ℝ ∞ φ)
    (hG : ContDiff ℝ ∞ G) (he : EqOn (G ∘ X) φ U)
    (hs : ∀ y ∈ equator (n+1), y ∉ X '' K → G y = 0 ∧ surfaceGradient (equator (n+1)) G y = 0)
    {b : E (n+2) → ℝ} (hb : ContDiff ℝ ∞ b) :
    wallMass D (wallChart i X j) (valL2 D (b ∘ wallChart i X j))
      (valL2 D (φ ∘ coordinateFaceLinear j)) = surfaceInner M b (G ∘ i) := by
  have hY := patch_wallChart hi hM hX hplane
  have hsub : D ⊆ coordinateFaceLinear j ⁻¹' U := by rw [hD]; exact preimage_mono hK
  rw [test_trace hY hplane hK hD hφ hG he, wallMass_chart hY hsub hb
    (show ContDiff ℝ ∞ (G ∘ i) from hG.comp i.toContinuousLinearMap.contDiff), surfaceInner]
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  have hm : ∀ᵐ x ∂surfaceMeasure M, x ∈ M := ae_restrict_mem hM.1.measurableSet
  filter_upwards [hm] with x hx hout
  have hi' : i x ∈ equator (n+1) := hi ▸ mem_image_of_mem i
    (show x ∈ unitSphere n from hM.2.2.1 _ hx)
  rw [comp_apply, (hs _ hi' (fun h => hout (image_wallChart hplane hK hD hx h))).1, mul_zero]

end YauGap.Robin
