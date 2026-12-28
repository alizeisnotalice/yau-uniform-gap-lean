module

public import YauGap.Geometry.ReillyJetGlue
public import YauGap.Normal.Inverse

@[expose] public section

open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Set
open YauGap.Harmonic YauGap.Limit YauGap.Regularity YauGap.Normal YauGap.Resolvent

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Separation.Round n → Bool}

/-- The spherical volume average is a continuous linear functional on the jet space. -/
def sphereJetAverage (n : ℕ) : SphereJet n →L[ℝ] ℝ :=
  let _ : IsFiniteMeasure (sideMeasure (unitSphere n)) := finite_sideMeasure _
  ((sphereVolume n).real univ)⁻¹ •
    (innerSL ℝ (Lp.const 2 (sideMeasure (unitSphere n)) (1 : ℝ))).comp (sphereValueL2 n)

theorem sphereJetAverage_smooth (f : LocalAmbient n → ℝ) (hf : ContDiff ℝ ∞ f) :
    sphereJetAverage n (sideJetL2 (unitSphere n) f hf) =
      (∫ q, f q ∂sphereVolume n) / (sphereVolume n).real univ := by
  let _ : IsFiniteMeasure (sideMeasure (unitSphere n)) := finite_sideMeasure _
  let one := Lp.const 2 (sideMeasure (unitSphere n)) (1 : ℝ)
  change ((sphereVolume n).real univ)⁻¹ *
    ⟪one, sphereValueL2 n (sideJetL2 (unitSphere n) f hf)⟫_ℝ = _
  have hI : ⟪one, sphereValueL2 n (sideJetL2 (unitSphere n) f hf)⟫_ℝ =
      ∫ q, f q ∂sphereVolume n := by
    rw [L2.inner_def, ← sideMeasure_unitSphere]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞))
      (μ := sideMeasure (unitSphere n)) (c := (1 : ℝ)), sphereValueL2_smooth_ae f hf] with q hOne hF
    change one q = 1 at hOne
    rw [hOne, hF, Real.inner_apply, one_mul]
  rw [hI, div_eq_mul_inv, mul_comm]

/-- Center a jet by subtracting its volume average as a constant scalar jet. -/
def centerSphereJet (n : ℕ) : SphereJet n →L[ℝ] SphereJet n :=
  ContinuousLinearMap.id ℝ _ -
    (sphereJetAverage n).smulRight (sideJetL2 (unitSphere n) (fun _ => 1) contDiff_const)

theorem centerSphereJet_smooth (f : LocalAmbient n → ℝ) (hf : ContDiff ℝ ∞ f) :
    centerSphereJet n (sideJetL2 (unitSphere n) f hf) =
      (centeredSphereJetIn n (centerSphereTest f hf)).val := by
  let d := (∫ q, f q ∂sphereVolume n) / (sphereVolume n).real univ
  change sideJetL2 (unitSphere n) f hf -
      sphereJetAverage n (sideJetL2 (unitSphere n) f hf) •
        sideJetL2 (unitSphere n) (fun _ => 1) contDiff_const =
    sideJetL2 (unitSphere n) (fun q => f q - d) (hf.sub contDiff_const)
  rw [sphereJetAverage_smooth]
  change sideJetL2 (unitSphere n) f hf - d •
      sideJetL2 (unitSphere n) (fun _ => 1) contDiff_const = _
  rw [sub_eq_add_neg, ← neg_smul,
    ← sideJetL2_const_mul (f := fun _ => 1) contDiff_const (-d),
    ← sideJetL2_add hf (contDiff_const.mul contDiff_const)]
  have he : (fun q : LocalAmbient n => f q + -d * 1) = fun q => f q - d := by
    funext q
    ring
  have hExt {g h : LocalAmbient n → ℝ} (hg : ContDiff ℝ ∞ g)
      (hh : ContDiff ℝ ∞ h) (e : g = h) :
      sideJetL2 (unitSphere n) g hg = sideJetL2 (unitSphere n) h hh := by
    subst h
    rfl
  exact hExt _ _ he

theorem sideGradientL2_centerSphereJet (p : SphereJet n) :
    sideGradientL2 (unitSphere n) (centerSphereJet n p) = sideGradientL2 (unitSphere n) p := by
  have hConst : sideGradientL2 (unitSphere n) (sideJetL2 (unitSphere n) (fun _ => 1) contDiff_const) = 0 := by
    apply Lp.ext
    filter_upwards [sideGradientL2_sideJetL2_ae (D := unitSphere n) (fun _ => 1) contDiff_const,
      Lp.coeFn_zero (LocalAmbient n) 2 (sideMeasure (unitSphere n))] with q hGrad hZero
    rw [hGrad, hZero]
    simp [roundGradient, gradient, roundProjection]
  change sideGradientL2 (unitSphere n) (p - sphereJetAverage n p •
    sideJetL2 (unitSphere n) (fun _ => 1) contDiff_const) = _
  rw [map_sub, map_smul, hConst, smul_zero, sub_zero]

/-- The centered global jet has the expected trace, with only its spherical
mean subtracted. -/
theorem exists_centered_gluedHarmonicSideJet (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c) (f : LocalAmbient n → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    ∃ p : sphereMeanZeroSpace n, p.val = centerSphereJet n (gluedHarmonicSideJet hM hc f hf) ∧
      sphereJetTrace hM p = surfaceL2 hM f hf.continuous -
        sphereJetAverage n (gluedHarmonicSideJet hM hc f hf) • surfaceOneL2 hM := by
  let u := gluedHarmonicSideJet hM hc f hf
  obtain ⟨v, hv, hTrace, hLim⟩ := exists_gluedHarmonicSideJet_approximants hM hc f hf
  let z := fun j => centeredSphereJetIn n (centerSphereTest (v j) (hv j))
  have hCenterLim : Tendsto (fun j => (z j).val) atTop (𝓝 (centerSphereJet n u)) := by
    refine (((centerSphereJet n).continuous.tendsto u).comp hLim).congr ?_
    intro j
    exact centerSphereJet_smooth (v j) (hv j)
  have hMem : centerSphereJet n u ∈ sphereMeanZeroSpace n :=
    (centeredSphereJet n).range.isClosed_topologicalClosure.mem_of_tendsto hCenterLim
      (Eventually.of_forall fun j => (z j).property)
  let p : sphereMeanZeroSpace n := ⟨centerSphereJet n u, hMem⟩
  have hp : Tendsto z atTop (𝓝 p) := tendsto_subtype_rng.mpr hCenterLim
  refine ⟨p, rfl, tendsto_nhds_unique (((sphereJetTrace hM).continuous.tendsto p).comp hp) ?_⟩
  have hAvg := ((sphereJetAverage n).continuous.tendsto u).comp hLim
  refine (tendsto_const_nhds.sub (hAvg.smul_const (surfaceOneL2 hM))).congr ?_
  intro j
  change surfaceL2 hM f hf.continuous -
      sphereJetAverage n (sideJetL2 (unitSphere n) (v j) (hv j)) • surfaceOneL2 hM =
    sphereJetTrace hM (z j)
  rw [show sphereJetTrace hM (z j) = centeredSurfaceRestriction hM (centerSphereTest (v j) (hv j))
    from sphereJetTrace_centered hM (trace_bound hM) (centerSphereTest (v j) (hv j)),
    sphereJetAverage_smooth]
  let d := (∫ q, v j q ∂sphereVolume n) / (sphereVolume n).real univ
  have hConst : Continuous (fun _ : LocalAmbient n => d) := continuous_const
  change surfaceL2 hM f hf.continuous - d • surfaceOneL2 hM =
    surfaceL2 hM (fun q => v j q - d) ((hv j).continuous.sub hConst)
  rw [surfaceL2_sub hM (hv j).continuous hConst, const_surfaceL2 hM]
  have hEq : surfaceL2 hM (v j) (hv j).continuous = surfaceL2 hM f hf.continuous := by
    apply Lp.ext
    filter_upwards [surfaceL2_ae hM (v j) (hv j).continuous, surfaceL2_ae hM f hf.continuous,
      ae_restrict_mem hM.1.measurableSet] with q hvq hfq hq
    rw [hvq, hfq, hTrace j hq]
  rw [hEq]

end

end YauGap.Geometry
