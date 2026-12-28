module

public import YauGap.Geometry.ReillyVariational
public import YauGap.Geometry.ReillyMixedEnergy

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Harmonic YauGap.Regularity

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Separation.Round n → Bool}

/-- Radial normalization preserves the gradient component of the actual variational jet
on the side's volume measure. -/
theorem sideGradientL2_ae_gradient_radialExtension_of_ae_valueSlot
    (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c) (s : Bool)
    {a F : LocalAmbient n → ℝ} (ha : ContDiff ℝ ∞ a) (hF : ContDiff ℝ ∞ F)
    (hRep : ∀ᵐ q ∂sideMeasure (Separation.region M c s),
      valueSlot (harmonicSideJet (Separation.region M c s) a ha q) = F q) :
    (sideGradientL2 (Separation.region M c s) (harmonicSideJet (Separation.region M c s) a ha) :
        LocalAmbient n → LocalAmbient n) =ᵐ[sideMeasure (Separation.region M c s)]
      gradient (radialExtension F) := by
  let D := Separation.region M c s
  have hSub : D ⊆ sphere (0 : LocalAmbient n) 1 := (Separation.region_subset M c s).trans sdiff_subset
  have hAE : ∀ᵐ q ∂sideMeasure D, q ∈ D := by
    rw [sideMeasure_eq_restrict hSub]
    exact ae_restrict_mem (hc.region_measurable hM s)
  have hJet := (harmonicSideJet_eq_sideJetL2_of_ae_valueSlot hM hc s ha hF hRep).1
  rw [hJet]
  filter_upwards [sideGradientL2_sideJetL2_ae (D := D) F hF, hAE] with q hGrad hq
  have hq1 : ‖q‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hSub hq
  exact hGrad.trans (gradient_radialExtension_eq_sphereProjectedGradient hq1 (hF.differentiable (by simp) q)).symm

/-- The sum of two side jet energies agrees with the regular bulk energy after
radially normalizing their smooth scalar representatives. -/
theorem classical_energy_eq_variational_of_ae_valueSlot
    (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c)
    {a : LocalAmbient n → ℝ} (ha : ContDiff ℝ ∞ a)
    {F : Bool → LocalAmbient n → ℝ} (hF : ∀ s, ContDiff ℝ ∞ (F s))
    (hRep : ∀ s, ∀ᵐ q ∂sideMeasure (Separation.region M c s),
      valueSlot (harmonicSideJet (Separation.region M c s) a ha q) = F s q) :
    (∫ q in sphere 0 1 \ M,
      glueSphereRegions M c (fun s y => ‖gradient (radialExtension (F s)) y‖ ^ 2) q ∂μHE[n + 1]) =
      ‖sideGradientL2 (Separation.region M c false) (harmonicSideJet (Separation.region M c false) a ha)‖ ^ 2 +
        ‖sideGradientL2 (Separation.region M c true) (harmonicSideJet (Separation.region M c true) a ha)‖ ^ 2 := by
  let A := fun s y => ‖gradient (radialExtension (F s)) y‖ ^ 2
  let En := glueSphereRegions M c A
  have hSub (s : Bool) : Separation.region M c s ⊆ sphere (0 : LocalAmbient n) 1 :=
    (Separation.region_subset M c s).trans sdiff_subset
  have hGradCont (s : Bool) (q : LocalAmbient n) (hq : q ∈ closure (Separation.region M c s)) :
      ContinuousAt (gradient (radialExtension (F s))) q := by
    have hq1 : ‖q‖ = 1 := by
      simpa only [mem_sphere, dist_zero_right] using closure_minimal (hSub s) isClosed_sphere hq
    have hq0 : q ≠ 0 := fun h => by simp [h] at hq1
    exact (contDiffAt_sphereGradient_of_contDiffAt (contDiffAt_radialExtension hq0 (hF s).contDiffAt)).continuousAt
  have hInt (s : Bool) : IntegrableOn En (Separation.region M c s) μHE[n + 1] := by
    have hCont : ContinuousOn (A s) (closure (Separation.region M c s)) := fun q hq =>
      ((hGradCont s q hq).norm.pow 2).continuousWithinAt
    exact (integrableOn_sphereRegion_of_continuousOn_closure hM hc s hCont).congr_fun
      (eqOn_glueSphereRegions A s).symm (hc.region_measurable hM s)
  have hEq (s : Bool) :
      (∫ q in Separation.region M c s, En q ∂μHE[n + 1]) =
        ‖sideGradientL2 (Separation.region M c s) (harmonicSideJet (Separation.region M c s) a ha)‖ ^ 2 := by
    rw [setIntegral_congr_fun (hc.region_measurable hM s) (eqOn_glueSphereRegions A s),
      ← sideMeasure_eq_restrict (hSub s), ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [sideGradientL2_ae_gradient_radialExtension_of_ae_valueSlot hM hc s ha (hF s) (hRep s)]
      with q hq
    change ‖gradient (radialExtension (F s)) q‖ ^ 2 = _
    rw [hq, real_inner_self_eq_norm_sq]
  change (∫ q in sphere 0 1 \ M, En q ∂μHE[n + 1]) = _
  rw [← Separation.region_union M c, setIntegral_union (Separation.region_disjoint M c)
    (hc.region_measurable hM true) (hInt false) (hInt true), hEq false, hEq true]

end

end YauGap.Geometry
