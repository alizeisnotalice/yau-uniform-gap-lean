module

public import YauGap.Extension.EquatorWeak
public import YauGap.Extension.Interior
public import YauGap.Extension.Gluing

/-! # Smooth representatives on open sides of the sphere -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Function Topology Metric
open scoped ContDiff

namespace YauGap.Extension

open Harmonic Geometry Regularity Separation

variable {n : ℕ} {M O : Set (E (n+2))} {f : E (n+2) → ℝ}
    {hM : Hypersurface M}

theorem WeakDirichlet.representative_inside (w : WeakDirichlet hM O f) (hn : 0 < n)
    {x : E (n+2)} (hx : x ∈ M ∩ O) : LocalRepresentative w.u O x := by
  obtain ⟨U,X,hX,z,hz,rfl⟩ := hM.2.2.2.1 x hx.1
  obtain ⟨V,hv,hm,hvu,_,g,hg,he⟩ := w.smooth_interior hn hX hz hx.2
  exact ambient_on_side hM hX w.isOpen hv hvu hm hg
    (he.filter_mono (ae_mono (Measure.restrict_mono_set _ inter_subset_left)))

theorem WeakDirichlet.representative_outside (w : WeakDirichlet hM O f)
    {x : E (n+2)} (hx : x ∉ closure (M ∩ O)) : LocalRepresentative w.u O x := by
  refine ⟨(closure (M ∩ O))ᶜ,isClosed_closure.isOpen_compl,hx,0,contDiff_const,?_⟩
  apply (ae_restrict_iff' (isClosed_closure.isOpen_compl.inter w.isOpen).measurableSet).mpr
  have h : ∀ᵐ y ∂surfaceMeasure M, y ∈ M := ae_restrict_mem hM.1.measurableSet
  filter_upwards [h] with y hy hym
  exact (hym.1 (subset_closure ⟨hy,hym.2⟩)).elim

variable {i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2)} {D : Set (E (n+2))}
  {p : SideJetSpace D} {hE : Hypersurface (equator (n+1))}

theorem value_eq_pullback
    (w : WeakDirichlet hE (i.toContinuousLinearMap.adjoint ⁻¹' O) (roundLift i f))
    (hi : i '' unitSphere n = equator (n+1))
    (hp : Tendsto (fun j => sideJetL2 D (w.seq j ∘ i)
        ((w.smooth j).comp i.toContinuousLinearMap.contDiff)) atTop (𝓝 p)) :
    ∀ᵐ x ∂sideMeasure D, valueSlot (p x) = w.u (i x) := by
  obtain ⟨k,hk,ht⟩ := (tendstoInMeasure_of_tendsto_Lp w.values).exists_seq_tendsto_ae
  have he : ∀ᵐ y ∂surfaceMeasure (equator (n+1)),
      Tendsto (fun j => w.seq (k j) y) atTop (𝓝 (w.u y)) := by
    have hf : ∀ᵐ y ∂surfaceMeasure (equator (n+1)),
        ∀ j, surfaceL2 hE (w.seq j) (w.smooth j).continuous y = w.seq j y :=
      ae_all_iff.mpr fun j => surfaceL2_ae _ _ _
    filter_upwards [ht,hf] with y hy hz
    exact hy.congr fun j => hz (k j)
  have hm : ∀ᵐ y ∂(sphereVolume n).map i,
      Tendsto (fun j => w.seq (k j) y) atTop (𝓝 (w.u y)) := by
    rw [map_sphereVolume hi]
    exact he
  have hu : ∀ᵐ x ∂sideMeasure D, Tendsto (fun j => w.seq (k j) (i x)) atTop (𝓝 (w.u (i x))) :=
    (ae_of_ae_map i.continuous.aemeasurable hm).filter_mono (ae_mono Measure.restrict_le_self)
  obtain ⟨l,hl,ht'⟩ := (tendstoInMeasure_of_tendsto_Lp (hp.comp hk.tendsto_atTop)).exists_seq_tendsto_ae
  have hz : ∀ᵐ x ∂sideMeasure D, ∀ j, sideJetL2 D (w.seq j ∘ i)
      ((w.smooth j).comp i.toContinuousLinearMap.contDiff) x = roundJet (w.seq j ∘ i) x :=
    ae_all_iff.mpr fun j => sideJetL2_ae _ _
  filter_upwards [hu,ht',hz] with x hx hx' hxj
  have hd := (valueSlot.continuous.tendsto (p x)).comp hx'
  apply tendsto_nhds_unique _ (hx.comp hl.tendsto_atTop)
  exact hd.congr fun j => congrArg valueSlot (hxj (k (l j)))

theorem smooth_side_of_boundary
    (w : WeakDirichlet hE (i.toContinuousLinearMap.adjoint ⁻¹' O) (roundLift i f))
    (hi : i '' unitSphere n = equator (n+1)) (hD : D = unitSphere n ∩ O) (ho : IsOpen O)
    (hp : Tendsto (fun j => sideJetL2 D (w.seq j ∘ i)
        ((w.smooth j).comp i.toContinuousLinearMap.contDiff)) atTop (𝓝 p))
    (hb : ∀ x ∈ closure D, x ∉ D →
      LocalRepresentative w.u (i.toContinuousLinearMap.adjoint ⁻¹' O) (i x)) :
    ∃ F : E (n+2) → ℝ, ContDiff ℝ ∞ F ∧ ∀ᵐ x ∂sideMeasure D, valueSlot (p x) = F x := by
  let S := i.toContinuousLinearMap.adjoint ⁻¹' O
  have hmap : MapsTo i.toContinuousLinearMap.adjoint (equator (n+1) ∩ S) D := by
    rintro y ⟨hy,hs⟩
    obtain ⟨x,hx,rfl⟩ := hi.symm.subset hy
    rw [hD]
    exact ⟨by rw [adjoint_isometry_apply]; exact hx,hs⟩
  have hloc (y) (hy : y ∈ equator (n+1)) : LocalRepresentative w.u S y := by
    by_cases hm : y ∈ closure (equator (n+1) ∩ S)
    · by_cases hs : y ∈ S
      · exact w.representative_inside (Nat.succ_pos n) ⟨hy,hs⟩
      · obtain ⟨x,hx,rfl⟩ := hi.symm.subset hy
        have h := hmap.closure i.toContinuousLinearMap.adjoint.continuous hm
        rw [adjoint_isometry_apply] at h
        refine hb x h fun h' => hs ?_
        change i.toContinuousLinearMap.adjoint (i x) ∈ O
        rw [adjoint_isometry_apply]
        exact (hD.subset h').2
    · exact w.representative_outside hm
  obtain ⟨F,hF,he⟩ := glue_on_side hE w.isOpen hloc
  refine ⟨F ∘ i,hF.comp i.toContinuousLinearMap.contDiff,?_⟩
  have hm : ∀ᵐ y ∂(sphereVolume n).map i, y ∈ S → w.u y = F y := by
    rw [map_sphereVolume hi]
    exact (ae_restrict_iff' w.isOpen.measurableSet).mp he
  have hd : MeasurableSet D := by rw [hD]; exact (isCompact_unitSphere n).measurableSet.inter ho.measurableSet
  filter_upwards [value_eq_pullback w hi hp, ae_restrict_mem (μ := sphereVolume n) hd,
    (ae_of_ae_map i.continuous.aemeasurable hm).filter_mono (ae_mono Measure.restrict_le_self)]
    with x hx hxD hx'
  exact hx.trans (hx' (by change i.toContinuousLinearMap.adjoint (i x) ∈ O
                          rw [adjoint_isometry_apply]
                          exact (hD.subset hxD).2))

end YauGap.Extension
