module

public import YauGap.Area.Integral
public import YauGap.Limit.PoissonSeparation
public import YauGap.Geometry.ReillyRegionStokes
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public noncomputable section

open scoped ContDiff ENNReal MeasureTheory Topology
open Filter Function MeasureTheory Set

namespace YauGap.Limit

open Geometry Harmonic Separation

/-- Positive chart density transfers Hausdorff null sets to Lebesgue null sets
in actual regular coordinates. -/
theorem ae_chart_avoids_hausdorffNull {d m : ℕ} {X : E d → E m} {U K : Set (E d)}
    (hX : Continuous X) (hReg : Area.Regular U X) (hK : MeasurableSet K) (hKU : K ⊆ U)
    {A : Set (E m)} (hA : MeasurableSet A) (hA₀ : (μHE[d] : Measure (E m)) A = 0) :
    ∀ᵐ x ∂volume.restrict K, X x ∉ A := by
  let S := X ⁻¹' A ∩ K
  have hS : MeasurableSet S := (hA.preimage hX.measurable).inter hK
  have hSU : S ⊆ U := inter_subset_right.trans hKU
  have hNull : (μHE[d] : Measure (E m)) (X '' S) = 0 := by
    refine measure_mono_null ?_ hA₀
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1
  have heq := congrArg (fun μ : Measure (E m) => μ univ)
    (Area.map_chartMeasure hReg hS hSU)
  rw [Measure.map_apply hX.measurable MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ,
    hNull, Area.chartMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at heq
  have hJ : AEMeasurable (fun x => ENNReal.ofReal (Area.jacobian X x)) (volume.restrict S) :=
    ((Area.continuousOn_jacobian hReg).mono hSU).aemeasurable hS |>.ennreal_ofReal
  have hzero := (lintegral_eq_zero_iff' hJ).1 heq
  have hz : ∀ᵐ x ∂volume.restrict S, x ∉ (univ : Set (E d)) := by
    filter_upwards [hzero, ae_restrict_mem hS] with x hx hxS
    have hpos := ENNReal.ofReal_pos.mpr (Area.jacobian_pos hReg (hSU hxS))
    exact (hpos.ne' hx).elim
  have hSV : volume S = 0 := by
    simpa only [Measure.restrict_apply_univ] using (measure_eq_zero_iff_ae_notMem.mpr hz)
  have hKA : (volume.restrict K) (X ⁻¹' A) = 0 := by
    rw [Measure.restrict_apply (hA.preimage hX.measurable)]
    exact hSV
  exact measure_eq_zero_iff_ae_notMem.mp hKA

theorem ae_chart_avoids_spherical_interface
    {n : ℕ} {M : Set (E (n + 2))} (hM : Hypersurface M)
    {X : E (n + 1) → E (n + 2)} {U K : Set (E (n + 1))}
    (hX : Continuous X) (hReg : Area.Regular U X) (hK : MeasurableSet K) (hKU : K ⊆ U) :
    ∀ᵐ x ∂volume.restrict K, X x ∉ M := by
  have h₀ := sphereVolume_interface_null hM
  have hMS : M ⊆ unitSphere n := fun x hx => hM.2.2.1 x hx
  change ((μHE[n + 1] : Measure (E (n + 2))).restrict (unitSphere n)) M = 0 at h₀
  rw [Measure.restrict_eq_self _ hMS] at h₀
  exact ae_chart_avoids_hausdorffNull hX hReg hK hKU hM.1.measurableSet h₀

/-- Off the null interface, the physical chamber derivative is the ordinary derivative of
the pulled-back glued potential. -/
theorem ae_fderiv_glueSphereRegions_comp
    {n : ℕ} {M : Set (E (n + 2))} {c : Round n → Bool}
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {X : E (n + 1) → E (n + 2)} {U K : Set (E (n + 1))}
    (hX : Continuous X) (hReg : Area.Regular U X) (hK : MeasurableSet K) (hKU : K ⊆ U)
    (hSphere : ∀ x, X x ∈ unitSphere n)
    (f : Bool → E (n + 2) → ℝ)
    (hf : ∀ s q, q ∈ region M c s → DifferentiableAt ℝ (f s) q) (v : E (n + 1)) :
    (fun x => fderiv ℝ (glueSphereRegions M c f ∘ X) x v) =ᵐ[volume.restrict K]
      (fun x => glueSphereRegions M c
        (fun s q => fderiv ℝ (f s) q (fderiv ℝ X x v)) (X x)) := by
  filter_upwards [ae_chart_avoids_spherical_interface hM hX hReg hK hKU,
    ae_restrict_mem (μ := (volume : Measure (E (n + 1)))) hK] with x hx hxK
  have hxRegion : X x ∈ region M c false ∪ region M c true := by
    rw [region_union]
    exact ⟨by simpa [Round, unitSphere] using hSphere x, hx⟩
  have hXd := (hReg.2.1.contDiffAt (hReg.1.mem_nhds (hKU hxK))).differentiableAt (by simp)
  have hside (s : Bool) (hxs : X x ∈ region M c s) :
      fderiv ℝ (glueSphereRegions M c f ∘ X) x v =
        glueSphereRegions M c (fun s q => fderiv ℝ (f s) q (fderiv ℝ X x v)) (X x) := by
    obtain ⟨O, hO, hOs⟩ := hc.region_open hM s
    have hN := hX.continuousAt.tendsto.eventually (hO.mem_nhds ((hOs ▸ hxs).2))
    have he : glueSphereRegions M c f ∘ X =ᶠ[𝓝 x] f s ∘ X := by
      filter_upwards [hN] with y hy
      exact eqOn_glueSphereRegions f s (hOs.symm ▸ ⟨by simpa [Round, unitSphere] using hSphere y, hy⟩)
    rw [he.fderiv_eq, fderiv_comp x (hf s (X x) hxs) hXd,
      ContinuousLinearMap.comp_apply,
      eqOn_glueSphereRegions (fun s q => fderiv ℝ (f s) q (fderiv ℝ X x v)) s hxs]
  exact hxRegion.elim (hside false) (hside true)

end YauGap.Limit
