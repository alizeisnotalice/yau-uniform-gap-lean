module

public import YauGap.Extension.RegionPatch

/-! # The hypersurface chart cut out by a flat interface in a sphere chart -/

@[expose] public noncomputable section

open MeasureTheory Filter Function Set Topology Metric
open scoped ContDiff

namespace YauGap.Robin

open Harmonic Geometry Separation Regularity Extension

variable {n : ℕ} {i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2)}
    {M : Set (E (n+2))} {U : Set (E (n+1))} {X : E (n+1) → E ((n+1)+2)}
    {j : Fin (n+1)}

def wallChart (i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2)) (X : E (n+1) → E ((n+1)+2))
    (j : Fin (n+1)) : E n → E (n+2) :=
  i.toContinuousLinearMap.adjoint ∘ X ∘ coordinateFaceLinear j

theorem face_preimage {p : E (n+1)} (hp : p j = 0) :
    coordinateFaceLinear j (coordinateFaceSplit j p).1 = p := by
  simpa only [coordinateFaceLift, hp, zero_smul, zero_add] using coordinateFaceLift_split_fst j p

theorem face_closedEmbedding (j : Fin (n+1)) : IsClosedEmbedding (coordinateFaceLinear j) :=
  LinearMap.isClosedEmbedding_of_injective (f := (coordinateFaceLinear j).toLinearMap)
    (LinearMap.ker_eq_bot.mpr (coordinateFaceLinear_injective j))

theorem wallChart_lift (hplane : ∀ z ∈ U, X z ∈ i '' M ↔ z j = 0)
    {y : E n} (hy : coordinateFaceLinear j y ∈ U) :
    i (wallChart i X j y) = X (coordinateFaceLinear j y) := by
  obtain ⟨x,_,hx⟩ := (hplane _ hy).mpr (tangent_coordinate_zero j y)
  unfold wallChart
  simp only [comp_apply, ← hx, adjoint_isometry_apply]

theorem patch_wallChart (hi : i '' unitSphere n = equator (n+1)) (hM : Hypersurface M)
    (hX : Patch (equator (n+1)) U X) (hplane : ∀ z ∈ U, X z ∈ i '' M ↔ z j = 0) :
    Patch M (coordinateFaceLinear j ⁻¹' U) (wallChart i X j) := by
  let A := coordinateFaceLinear j
  let V := A ⁻¹' U
  have ho : IsOpen V := hX.1.preimage A.continuous
  have hy : ContDiffOn ℝ ∞ (wallChart i X j) V :=
    i.toContinuousLinearMap.adjoint.contDiff.comp_contDiffOn
      (hX.2.1.comp A.contDiff.contDiffOn (mapsTo_preimage _ _))
  have he : EqOn (i ∘ wallChart i X j) (X ∘ A) V :=
    fun _ hz => wallChart_lift hplane hz
  refine ⟨ho,hy,?_,?_,?_⟩
  · intro y hy'
    have heq : (i ∘ wallChart i X j) =ᶠ[𝓝 y] X ∘ A := he.eventuallyEq_of_mem (ho.mem_nhds hy')
    have hd := heq.fderiv_eq (𝕜 := ℝ)
    have hdX := (hX.2.1.contDiffAt (hX.1.mem_nhds (show A y ∈ U from hy'))).differentiableAt
      (by simp)
    have hdY := (hy.contDiffAt (ho.mem_nhds hy')).differentiableAt (by simp)
    rw [fderiv_comp _ (show DifferentiableAt ℝ i _ from i.toContinuousLinearMap.differentiableAt) hdY,
      fderiv_comp _ hdX A.differentiableAt, A.fderiv] at hd
    intro v w hvw
    apply coordinateFaceLinear_injective j
    apply hX.2.2.1 _ hy'
    change ((fderiv ℝ X (A y)).comp A) v = ((fderiv ℝ X (A y)).comp A) w
    rw [← hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hvw]
  · let g : V → U := fun y => ⟨A y, y.property⟩
    have hg : IsEmbedding g := IsEmbedding.subtypeVal.of_comp_iff.mp
      ((face_closedEmbedding j).isEmbedding.comp IsEmbedding.subtypeVal)
    apply i.isometry.isEmbedding.of_comp_iff.mp
    have hh : i ∘ V.domRestrict (wallChart i X j) = U.domRestrict X ∘ g :=
      funext fun y => he y.property
    rw [hh]
    exact hX.2.2.2.1.comp hg
  · obtain ⟨O,hO,himg⟩ := hX.2.2.2.2
    refine ⟨i ⁻¹' O, hO.preimage i.continuous, ?_⟩
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hy' : A y ∈ U := hy
      have hh := wallChart_lift hplane hy'
      have hw : X (A y) ∈ i '' M := (hplane _ hy').mpr (tangent_coordinate_zero j y)
      have ho' : X (A y) ∈ equator (n+1) ∩ O := himg ▸ mem_image_of_mem X hy'
      exact ⟨i.injective.mem_set_image.mp (hh.symm ▸ hw), by rw [mem_preimage, hh]; exact ho'.2⟩
    · rintro ⟨hx,ho'⟩
      have hx' : i x ∈ equator (n+1) := hi ▸ mem_image_of_mem i
        (show x ∈ unitSphere n from hM.2.2.1 _ hx)
      obtain ⟨p,hp,hpx⟩ := himg.symm.subset ⟨hx',ho'⟩
      have h0 : p j = 0 := (hplane _ hp).mp ⟨x,hx,hpx.symm⟩
      refine ⟨(coordinateFaceSplit j p).1, ?_, ?_⟩
      · change coordinateFaceLinear j _ ∈ U
        rwa [face_preimage h0]
      · simp only [wallChart, comp_apply, face_preimage h0, hpx, adjoint_isometry_apply]

end YauGap.Robin
