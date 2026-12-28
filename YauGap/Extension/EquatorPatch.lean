module

public import YauGap.Geometry.ReillyBoxSides
public import YauGap.Geometry.ReillyBoundaryNeighborhood
public import YauGap.Harmonic.SpherePoincare

/-! # Sphere boxes as actual regular charts in the equator -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Function Topology Metric
open scoped ContDiff

namespace YauGap.Extension

open Harmonic Geometry

variable {n m : ℕ} {i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2)}
    {O W : Set (E (n+1))} {V : Set (E (n+2))}
    {X : E (n+1) → E (n+2)} {a b : Fin (n+1) → ℝ}

theorem box_open (a b : Fin m → ℝ) : IsOpen (openCoordinateBox a b) := by
  let e := (EuclideanSpace.equiv (Fin m) ℝ).symm
  exact e.toHomeomorph.isOpenMap _ (isOpen_set_pi (finite_univ) (fun _ _ => isOpen_Ioo))

theorem box_compact (a b : Fin m → ℝ) : IsCompact (closedCoordinateBox a b) :=
  isCompact_Icc.image (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous

theorem embedding_within_box (hr : Area.Regular O X) (hbox : closedCoordinateBox a b ⊆ O)
    (hw : W ⊆ closedCoordinateBox a b) : IsEmbedding (W.domRestrict X) := by
  let K := closedCoordinateBox a b
  let : CompactSpace K := isCompact_iff_compactSpace.mp (box_compact a b)
  have he : IsEmbedding (K.domRestrict X) := by
    have hc : Continuous (K.domRestrict X) :=
      continuousOn_iff_continuous_domRestrict.mp (hr.2.1.continuousOn.mono hbox)
    exact (hc.isClosedEmbedding (fun p q hpq => Subtype.ext (hr.2.2.2
      (hbox p.property) (hbox q.property) hpq))).isEmbedding
  have hj : IsEmbedding (Set.inclusion hw) :=
    IsEmbedding.subtypeVal.of_comp_iff.mp (IsEmbedding.subtypeVal (p := fun x => x ∈ W))
  exact he.comp hj

theorem lifted_box_patch (hi : i '' unitSphere n = equator (n+1)) (hr : Area.Regular O X)
    (hbox : closedCoordinateBox a b ⊆ O)
    (hs : ∀ p ∈ O, ‖X p‖ = 1) (hv : IsOpen V)
    (hc : sphere 0 1 ∩ V ⊆ X '' openCoordinateBox a b) :
    Patch (equator (n+1)) (openCoordinateBox a b ∩ X ⁻¹' V) (i ∘ X) := by
  have hbo := (openCoordinateBox_subset_closed a b).trans hbox
  have hw : openCoordinateBox a b ∩ X ⁻¹' V ⊆ O := inter_subset_left.trans hbo
  have hdi (y) : DifferentiableAt ℝ i y := i.toContinuousLinearMap.differentiableAt
  have hfi (y) : fderiv ℝ i y = i.toContinuousLinearMap := i.toContinuousLinearMap.fderiv
  refine ⟨(hr.2.1.continuousOn.mono hbo).isOpen_inter_preimage (box_open a b) hv,
    i.toContinuousLinearMap.contDiff.comp_contDiffOn (hr.2.1.mono hw), ?_,
    i.isometry.isEmbedding.comp (embedding_within_box hr hbox
      (inter_subset_left.trans (openCoordinateBox_subset_closed a b))),
    i.toContinuousLinearMap.adjoint ⁻¹' V, hv.preimage i.toContinuousLinearMap.adjoint.continuous, ?_⟩
  · intro p hp
    have hd := (hr.2.1.contDiffAt (hr.1.mem_nhds (hw hp))).differentiableAt (by simp)
    rw [fderiv_comp _ (hdi _) hd, hfi]
    exact i.injective.comp (hr.2.2.1 _ (hw hp))
  · ext y
    constructor
    · rintro ⟨p,hp,rfl⟩
      refine ⟨hi.subset ⟨X p, hs _ (hw hp),rfl⟩, ?_⟩
      change i.toContinuousLinearMap.adjoint (i (X p)) ∈ V
      rw [adjoint_isometry_apply]
      exact hp.2
    · rintro ⟨hy,hv'⟩
      obtain ⟨x,hx,rfl⟩ := hi.symm.subset hy
      change i.toContinuousLinearMap.adjoint (i x) ∈ V at hv'
      rw [adjoint_isometry_apply] at hv'
      have hx' : x ∈ sphere 0 1 := by simpa only [mem_sphere, dist_zero_right] using (show ‖x‖ = 1 from hx)
      obtain ⟨p,hp,rfl⟩ := hc ⟨hx',hv'⟩
      exact ⟨p,⟨hp,hv'⟩,rfl⟩

end YauGap.Extension
