module

public import YauGap.Geometry.ReillyJetCenter
public import YauGap.Geometry.ReillyVariationalEnergy
public import YauGap.Normal.Operator

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Harmonic YauGap.Limit YauGap.Regularity YauGap.Normal YauGap.Resolvent

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Separation.Round n → Bool}

theorem sphereVolume_eq_sideMeasure_add (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c) :
    sphereVolume n = sideMeasure (Separation.region M c false) + sideMeasure (Separation.region M c true) := by
  rw [← Measure.restrict_union (Separation.region_disjoint M c) (hc.region_measurable hM true),
    Separation.region_union]
  have hSub : (sphere (0 : LocalAmbient n) 1 \ M) ⊆ sphere 0 1 := sdiff_subset
  change sphereVolume n = sideMeasure (sphere 0 1 \ M)
  rw [sideMeasure_eq_restrict hSub, restrict_sphere_sdiff_hypersurface hM]
  change (μHE[n + 1] : Measure (LocalAmbient n)).restrict {q | ‖q‖ = 1} =
    (μHE[n + 1] : Measure (LocalAmbient n)).restrict (sphere 0 1)
  rw [show {q : LocalAmbient n | ‖q‖ = 1} = sphere 0 1 from unitSphere_eq_sphere]

private theorem gluedSideGradient_ae (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c) (s : Bool)
    (a : LocalAmbient n → ℝ) (ha : ContDiff ℝ ∞ a) :
    (sideGradientL2 (unitSphere n) (gluedHarmonicSideJet hM hc a ha) : LocalAmbient n → LocalAmbient n)
      =ᵐ[sideMeasure (Separation.region M c s)]
      sideGradientL2 (Separation.region M c s) (harmonicSideJet (Separation.region M c s) a ha) := by
  let D := Separation.region M c s
  let snd := WithLp.sndL 2 ℝ ℝ (LocalAmbient n)
  have hL : ∀ᵐ q ∂sideMeasure D,
      sideGradientL2 (unitSphere n) (gluedHarmonicSideJet hM hc a ha) q =
        snd (gluedHarmonicSideJet hM hc a ha q) := by
    have hMono : sideMeasure D ≤ sideMeasure (unitSphere n) := by
      rw [sideMeasure_unitSphere]
      exact Measure.restrict_le_self
    exact (snd.coeFn_compLpL (gluedHarmonicSideJet hM hc a ha)).filter_mono (ae_mono hMono)
  filter_upwards [hL, gluedHarmonicSideJet_ae hM hc s a ha,
    snd.coeFn_compLpL (harmonicSideJet D a ha)] with q hLq hJq hRq
  rw [hLq, hJq]
  exact hRq.symm

/-- The classical outward charge of the two-sided harmonic extension is the charge
of the actual normal operator. Its Poisson potential has the original trace up to
the spherical volume normalization, and its gradient is the classical bulk gradient. -/
theorem normalPair_of_ae_valueSlot
    (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c)
    {a b : LocalAmbient n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {F : Bool → LocalAmbient n → ℝ} (hF : ∀ s, ContDiff ℝ ∞ (F s))
    (hRep : ∀ s, ∀ᵐ q ∂sideMeasure (Separation.region M c s),
      valueSlot (harmonicSideJet (Separation.region M c s) a ha q) = F s q)
    (hCharge : EqOn b (sphereTraceCharge M c (radialExtension ∘ F)) M) :
    let G := surfaceL2 hM b hb.continuous
    IsNormalPair hM (surfaceL2 hM a ha.continuous) G ∧
      ((sideGradientL2 (unitSphere n) (spherePoissonJet hM G).val : LocalAmbient n → LocalAmbient n)
        =ᵐ[sphereVolume n] glueSphereRegions M c (gradient ∘ radialExtension ∘ F)) := by
  classical
  let u : Bool → LocalAmbient n → ℝ := radialExtension ∘ F
  obtain ⟨hu, hRad, hHar, _⟩ := radial_sides_of_ae_valueSlot hM hc ha hF hRep
  let G := surfaceL2 hM b hb.continuous
  let d := sphereJetAverage n (gluedHarmonicSideJet hM hc a ha)
  obtain ⟨p, hP, hTrace⟩ := exists_centered_gluedHarmonicSideJet hM hc a ha
  have hGrad : (sideGradientL2 (unitSphere n) p.val : LocalAmbient n → LocalAmbient n)
      =ᵐ[sphereVolume n] glueSphereRegions M c (gradient ∘ u) := by
    rw [hP, sideGradientL2_centerSphereJet, sphereVolume_eq_sideMeasure_add hM hc, Filter.EventuallyEq, ae_add_measure_iff]
    have hOne (s : Bool) :
        (sideGradientL2 (unitSphere n) (gluedHarmonicSideJet hM hc a ha) : LocalAmbient n → LocalAmbient n)
          =ᵐ[sideMeasure (Separation.region M c s)] glueSphereRegions M c (gradient ∘ u) := by
      filter_upwards [gluedSideGradient_ae hM hc s a ha,
        sideGradientL2_ae_gradient_radialExtension_of_ae_valueSlot hM hc s ha (hF s) (hRep s),
        ae_restrict_mem (hc.region_measurable hM s)] with q h₁ h₂ hq
      rw [h₁, h₂, eqOn_glueSphereRegions (gradient ∘ u) s hq]
      rfl
    exact ⟨hOne false, hOne true⟩
  have hChargeTest (g : LocalAmbient n → ℝ) (hg : ContDiff ℝ ∞ g) :
      (∫ q, ⟪sideGradientL2 (unitSphere n) p.val q, roundGradient g q⟫_ℝ ∂sphereVolume n) =
        ∫ q, G q * g q ∂surfaceMeasure M := by
    have hEq : (∫ q, ⟪sideGradientL2 (unitSphere n) p.val q, roundGradient g q⟫_ℝ ∂sphereVolume n) =
        ∫ q, ⟪gradient g q, glueSphereRegions M c (gradient ∘ u) q⟫_ℝ ∂sphereVolume n := by
      apply integral_congr_ae
      filter_upwards [hGrad] with q hq
      let w := glueSphereRegions M c (gradient ∘ u) q
      have hW : ⟪w, q⟫_ℝ = 0 := by
        unfold w glueSphereRegions
        by_cases hy : q ∈ Separation.region M c false
        · rw [piecewise_eq_of_mem _ _ _ hy, Function.comp_apply, inner_gradient_left]
          exact hRad false q
        · rw [piecewise_eq_of_notMem _ _ _ hy, Function.comp_apply, inner_gradient_left]
          exact hRad true q
      rw [hq]
      change ⟪w, roundGradient g q⟫_ℝ = ⟪gradient g q, w⟫_ℝ
      rw [roundGradient, roundProjection, inner_sub_right, real_inner_smul_right,
        hW, mul_zero, sub_zero, real_inner_comm w]
    rw [hEq]
    have hClass := classical_twoSided_charge hM hc hu
      (fun s _ _ => Eventually.of_forall (hRad s)) hHar hg
    rw [restrict_sphere_sdiff_hypersurface hM] at hClass
    have hMeasure : sphereVolume n = (μHE[n + 1] : Measure (LocalAmbient n)).restrict (sphere 0 1) := by
      change (μHE[n + 1] : Measure (LocalAmbient n)).restrict {q | ‖q‖ = 1} = _
      rw [show {q : LocalAmbient n | ‖q‖ = 1} = sphere 0 1 from unitSphere_eq_sphere]
    rw [hMeasure, hClass]
    have hB : EqOn (fun q => g q * sphereTraceCharge M c u q) (fun q => b q * g q) M := by
      intro q hq
      change g q * sphereTraceCharge M c u q = b q * g q
      rw [← hCharge hq, mul_comm]
    refine (setIntegral_congr_fun hM.1.measurableSet hB).trans (integral_congr_ae ?_)
    filter_upwards [surfaceL2_ae hM b hb.continuous] with q hq
    change b q * g q = G q * g q
    rw [show G q = b q from hq]
  have hMean : (∫ q, G q ∂surfaceMeasure M) = 0 := by
    simpa [roundGradient, gradient, roundProjection] using (hChargeTest (fun _ => 1) contDiff_const).symm
  have hCentered : G ∈ centered hM := by
    rw [centered_iff, L2.inner_def]
    refine (integral_congr_ae ?_).trans hMean
    filter_upwards [surfaceL2_ae hM (fun _ => 1) continuous_const] with q hq
    change ⟪G q, surfaceL2 hM (fun _ => 1) continuous_const q⟫_ℝ = G q
    rw [hq, Real.inner_apply, mul_one]
  have hPpoisson : p = spherePoissonJet hM G := by
    apply spherePoissonJet_unique hM (trace_bound hM)
    intro g hg
    rw [spherePoissonCompensation, hMean, zero_div, zero_mul, sub_zero]
    exact hChargeTest g hg
  change IsNormalPair hM (surfaceL2 hM a ha.continuous) G ∧
    ((sideGradientL2 (unitSphere n) (spherePoissonJet hM G).val : LocalAmbient n → LocalAmbient n)
      =ᵐ[sphereVolume n] glueSphereRegions M c (gradient ∘ u))
  refine ⟨(pair_iff_potential hM _ _).mpr ⟨hCentered, -d, ?_⟩, ?_⟩
  · rw [← hPpoisson, hTrace, sub_eq_add_neg, neg_smul]
  · rw [← hPpoisson]
    exact hGrad

end

end YauGap.Geometry
