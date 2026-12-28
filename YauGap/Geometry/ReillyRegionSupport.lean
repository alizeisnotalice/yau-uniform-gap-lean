module

public import YauGap.Geometry.ReillyRegionStokes
public import YauGap.Harmonic.SpherePoincare

@[expose] public section

open scoped MeasureTheory Topology
open Filter Function MeasureTheory Metric Set

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

/-- Almost-everywhere vanishing on a relatively open sphere patch implies pointwise
vanishing for an ambient function continuous at each point of that patch. -/
theorem eq_zero_on_sphere_open_patch_of_ae_eq_zero
    {F : Type*} [NormedAddCommGroup F] {O : Set (LocalAmbient n)}
    (hO : IsOpen O) {B : LocalAmbient n → F}
    (hB : ∀ q ∈ sphere 0 1 ∩ O, ContinuousAt B q)
    (hAE : B =ᵐ[(μHE[n + 1] : Measure (LocalAmbient n)).restrict (sphere 0 1 ∩ O)] 0) :
    EqOn B 0 (sphere 0 1 ∩ O) := by
  let S := sphere (0 : LocalAmbient n) 1
  let μ : Measure (LocalAmbient n) := μHE[n + 1]
  have hM : MeasurableSet (S ∩ O) := isClosed_sphere.measurableSet.inter hO.measurableSet
  have hNull : μ ({q | B q ≠ 0} ∩ (S ∩ O)) = 0 := by
    have h := ae_iff.mp hAE
    rwa [Measure.restrict_apply' hM] at h
  intro q hq
  by_contra hne
  have hPos : ∀ᶠ y in 𝓝 q, 0 < ‖B y‖ :=
    continuousAt_const.eventually_lt (hB q hq).norm (norm_pos_iff.mpr hne)
  obtain ⟨V, hV, hVo, hqV⟩ := _root_.mem_nhds_iff.mp (hPos.and (hO.mem_nhds hq.2))
  have hVS : V ∩ S ⊆ {q | B q ≠ 0} ∩ (S ∩ O) := fun y hy =>
    ⟨norm_pos_iff.mp ((hV hy.1).1), hy.2, (hV hy.1).2⟩
  have hVzero := measure_mono_null hVS hNull
  have hqS : q ∈ Harmonic.unitSphere n := by
    simpa only [Harmonic.unitSphere, mem_ofPred_eq, mem_sphere, dist_zero_right] using hq.1
  have hVpos := Harmonic.sphereVolume_pos_of_mem_open hVo hqS hqV
  rw [Harmonic.sphereVolume, Absorption.sphereMeasure, Measure.restrict_apply hVo.measurableSet] at hVpos
  have he : V ∩ {y : LocalAmbient n | ‖y‖ = 1} = V ∩ S := by
    ext y
    simp [S]
  rw [he, hVzero] at hVpos
  exact (lt_irrefl _ hVpos)

theorem eq_zero_on_sphereRegion_of_ae_eq_zero (hM : Hypersurface M)
    {c : Separation.Round n → Bool} (hc : Separation.GlobalSides (Separation.wall M) c)
    (s : Bool) {F : Type*} [NormedAddCommGroup F] {B : LocalAmbient n → F}
    (hB : ∀ q ∈ Separation.region M c s, ContinuousAt B q)
    (hAE : B =ᵐ[(μHE[n + 1] : Measure (LocalAmbient n)).restrict (Separation.region M c s)] 0) :
    EqOn B 0 (Separation.region M c s) := by
  obtain ⟨O, hO, he⟩ := hc.region_open hM s
  rw [he] at hB hAE ⊢
  exact eq_zero_on_sphere_open_patch_of_ae_eq_zero hO hB hAE

theorem integrableOn_sphereRegion_of_continuousOn_closure
    {M : Set (LocalAmbient n)} (hM : Hypersurface M)
    {c : Separation.Round n → Bool} (hc : Separation.GlobalSides (Separation.wall M) c)
    (s : Bool) {F : Type*} [NormedAddCommGroup F] {B : LocalAmbient n → F}
    (hB : ContinuousOn B (closure (Separation.region M c s))) :
    IntegrableOn B (Separation.region M c s) μHE[n + 1] := by
  let S := sphere (0 : LocalAmbient n) 1
  let D := Separation.region M c s
  have hDS : D ⊆ S := (Separation.region_subset M c s).trans sdiff_subset
  have hC : IsCompact (closure D) := (isCompact_sphere _ _).of_isClosed_subset isClosed_closure
    (closure_minimal hDS isClosed_sphere)
  have hμ : (μHE[n + 1] : Measure (LocalAmbient n)) D ≠ ⊤ :=
    ne_top_of_le_ne_top measure_unitSphere_ne_top (measure_mono hDS)
  exact hB.integrableOn_of_subset_isCompact hC (hc.region_measurable hM s) subset_closure hμ

end

end YauGap.Geometry
