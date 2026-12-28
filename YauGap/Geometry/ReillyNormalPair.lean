module

public import YauGap.Geometry.ReillyNormalInverse
public import YauGap.Geometry.ReillyQuadratic

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Harmonic YauGap.Limit YauGap.Regularity YauGap.Normal YauGap.Resolvent

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Separation.Round n → Bool}

/-- For the actual Dirichlet-to-Neumann operator, the distributional charge, bulk energy,
and regular Hessian identities hold simultaneously for the two-sided harmonic extension.
Only smooth scalar representatives of the two weak Dirichlet solutions are needed. -/
theorem normalPair_reilly_of_ae_valueSlot
    (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c)
    {a : LocalAmbient n → ℝ} (ha : ContDiff ℝ ∞ a)
    {F : Bool → LocalAmbient n → ℝ} (hF : ∀ s, ContDiff ℝ ∞ (F s))
    (hRep : ∀ s, ∀ᵐ q ∂sideMeasure (Separation.region M c s),
      valueSlot (harmonicSideJet (Separation.region M c s) a ha q) = F s q) :
    let u := radialExtension ∘ F
    ∃ b : LocalAmbient n → ℝ, ∃ hb : ContDiff ℝ ∞ b,
      let G := surfaceL2 hM b hb.continuous
      let p := spherePoissonJet hM G
      let H := glueSphereRegions M c (sphereHessianSquared ∘ u)
      EqOn b (sphereTraceCharge M c u) M ∧ IsNormalPair hM (surfaceL2 hM a ha.continuous) G ∧
      (∀ g : LocalAmbient n → ℝ, ContDiff ℝ ∞ g →
        (∫ q, ⟪sideGradientL2 (unitSphere n) p.val q, roundGradient g q⟫_ℝ ∂sphereVolume n) =
          surfaceInner M b g) ∧
      (∫ q, ‖sideGradientL2 (unitSphere n) p.val q‖ ^ 2 ∂sphereVolume n) = surfaceInner M a b ∧
      (∫ q, H q ∂sphereVolume n) = 2 * thresholdForm M a b ∧ 0 ≤ thresholdForm M a b := by
  let u := radialExtension ∘ F
  obtain ⟨hu, hRad, hHar, hTr⟩ := radial_sides_of_ae_valueSlot hM hc ha hF hRep
  obtain ⟨b, hb, hB, hEnergy, hReilly⟩ := classical_twoSided_reilly hM hc ha hu
    (fun s _ _ => Eventually.of_forall (hRad s)) hHar hTr
  let G := surfaceL2 hM b hb.continuous
  have hData := normalPair_of_ae_valueSlot hM hc ha hb hF hRep hB
  have hPair : IsNormalPair hM (surfaceL2 hM a ha.continuous) G := hData.1
  let p := spherePoissonJet hM G
  let H := glueSphereRegions M c (sphereHessianSquared ∘ u)
  have hμ : (μHE[n + 1] : Measure (LocalAmbient n)).restrict (sphere 0 1 \ M) = sphereVolume n :=
    (restrict_sphere_sdiff_hypersurface hM).trans (by
      change (μHE[n + 1] : Measure (LocalAmbient n)).restrict (sphere 0 1) =
        (μHE[n + 1] : Measure (LocalAmbient n)).restrict {q | ‖q‖ = 1}
      rw [show {q : LocalAmbient n | ‖q‖ = 1} = sphere 0 1 from unitSphere_eq_sphere])
  have hEnergy' :
      (∫ q, ‖sideGradientL2 (unitSphere n) p.val q‖ ^ 2 ∂sphereVolume n) = surfaceInner M a b := by
    rw [← hμ, surfaceInner]
    refine (integral_congr_ae ?_).trans hEnergy
    rw [hμ]
    filter_upwards [hData.2] with q hq
    rw [hq]
    have hCommute (t : Bool) (hq' : q ∈ Separation.region M c t) :
        ‖glueSphereRegions M c (gradient ∘ u) q‖ ^ 2 =
          glueSphereRegions M c (fun s y => ‖gradient (u s) y‖ ^ 2) q := by
      rw [eqOn_glueSphereRegions (gradient ∘ u) t hq',
        eqOn_glueSphereRegions (fun s y => ‖gradient (u s) y‖ ^ 2) t hq']
      rfl
    by_cases hq₀ : q ∈ Separation.region M c false
    · exact hCommute false hq₀
    · simp [glueSphereRegions, hq₀]
  have hReilly' : (∫ q, H q ∂sphereVolume n) = 2 * thresholdForm M a b := by
    rw [← hμ, thresholdForm, surfaceInner]
    change (∫ q in sphere 0 1 \ M, glueSphereRegions M c (sphereHessianSquared ∘ u) q
      ∂μHE[n + 1]) = _
    rw [hReilly]
    unfold surfaceMeasure
    ring
  have hHess : 0 ≤ ∫ q, H q ∂sphereVolume n := by
    rw [← hμ]
    apply setIntegral_nonneg (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
    intro q hq
    have hq' : q ∈ Separation.region M c false ∪ Separation.region M c true := by
      rwa [Separation.region_union]
    have hqS : ‖q‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hq.1
    have hOne (s : Bool) (hs : q ∈ Separation.region M c s) : 0 ≤ H q := by
      change 0 ≤ glueSphereRegions M c (sphereHessianSquared ∘ u) q
      rw [eqOn_glueSphereRegions (sphereHessianSquared ∘ u) s hs]
      exact sphereHessianSquared_nonneg hqS ((hu s q (subset_closure hs)).of_le (by simp))
        (Eventually.of_forall (hRad s))
    exact hq'.elim (hOne false) (hOne true)
  refine ⟨b, hb, hB, hPair, ?_, hEnergy', hReilly', by linarith⟩
  intro g hg
  have hCentered := ((pair_iff_potential hM _ _).mp hPair).1
  have hMean : (∫ q, G q ∂surfaceMeasure M) = 0 := centered_mean hM ⟨G, hCentered⟩
  have hW := spherePoissonJet_weak hM (trace_bound hM) G g hg
  rw [spherePoissonCompensation, hMean, zero_div, zero_mul, sub_zero] at hW
  refine hW.trans (integral_congr_ae ?_)
  filter_upwards [surfaceL2_ae hM b hb.continuous] with q hq
  change G q * g q = b q * g q
  rw [show G q = b q from hq]


/-- Continuous lifts with equal surface L² classes agree on the whole hypersurface. -/
theorem eqOn_of_surfaceL2_eq (hM : Hypersurface M) {f g : LocalAmbient n → ℝ}
    (hf : Continuous f) (hg : Continuous g) (he : surfaceL2 hM f hf = surfaceL2 hM g hg) :
    EqOn f g M := by
  have h0 : surfaceL2 hM (fun q => f q - g q) (hf.sub hg) = 0 := by
    rw [surfaceL2_sub hM hf hg, he, sub_self]
  have hm : surfaceMass M (fun q => f q - g q) = 0 := by
    rw [← surfaceL2_norm_sq hM (f := fun q => f q - g q) (hf.sub hg), h0, norm_zero]
    norm_num
  intro q hq
  by_contra h
  exact (surfaceMass_pos hM (hf.sub hg) hq (sub_ne_zero.mpr h)).ne' hm

/-- Any smooth representative of a charge in the actual normal graph agrees
pointwise with the sum of the two outward derivatives. -/
theorem eqOn_sphereTraceCharge_of_normalPair
    (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c)
    {a b : LocalAmbient n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {F : Bool → LocalAmbient n → ℝ} (hF : ∀ s, ContDiff ℝ ∞ (F s))
    (hRep : ∀ s, ∀ᵐ q ∂sideMeasure (Separation.region M c s),
      valueSlot (harmonicSideJet (Separation.region M c s) a ha q) = F s q)
    (hPair : IsNormalPair hM (surfaceL2 hM a ha.continuous) (surfaceL2 hM b hb.continuous)) :
    EqOn b (sphereTraceCharge M c (radialExtension ∘ F)) M := by
  obtain ⟨B, hB, hEq, hGraph, _⟩ := normalPair_reilly_of_ae_valueSlot hM hc ha hF hRep
  have hL := Normal.Reciprocal.unique (centered hM) (inverseNormal hM) hPair hGraph
  exact (eqOn_of_surfaceL2_eq hM hb.continuous hB.continuous hL).trans hEq

end

end YauGap.Geometry
