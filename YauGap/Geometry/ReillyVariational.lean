module

public import YauGap.Geometry.ReillySideTrace
public import YauGap.Geometry.ReillyWeakHarmonic
public import YauGap.Geometry.ReillyHessianRigidity

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Harmonic YauGap.Regularity

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Separation.Round n → Bool}

/-- Radial normalization of the given smooth scalar representatives gives
classical harmonic functions with the original trace. -/
theorem radial_sides_of_ae_valueSlot (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c)
    {a : LocalAmbient n → ℝ} (ha : ContDiff ℝ ∞ a)
    {F : Bool → LocalAmbient n → ℝ} (hF : ∀ s, ContDiff ℝ ∞ (F s))
    (hValue : ∀ s, ∀ᵐ q ∂sideMeasure (Separation.region M c s),
      valueSlot (harmonicSideJet (Separation.region M c s) a ha q) = F s q) :
    let u := radialExtension ∘ F
    (∀ s q, q ∈ closure (Separation.region M c s) → ContDiffAt ℝ ∞ (u s) q) ∧
    (∀ s q, fderiv ℝ (u s) q q = 0) ∧
    (∀ s q, q ∈ Separation.region M c s → Laplacian.laplacian (u s) q = 0) ∧
    (∀ s, EqOn (u s) a M) := by
  have hJet (s : Bool) := harmonicSideJet_eq_sideJetL2_of_ae_valueSlot hM hc s ha (hF s) (hValue s)
  have hClosedSphere (s : Bool) : closure (Separation.region M c s) ⊆ sphere (0 : LocalAmbient n) 1 :=
    closure_minimal ((Separation.region_subset M c s).trans sdiff_subset) isClosed_sphere
  have hWeak (s : Bool) (g : LocalAmbient n → ℝ) (hg : ContDiff ℝ ∞ g)
      (hSupp : tsupport g ∩ sphere 0 1 ⊆ Separation.region M c s) :
      (∫ q in Separation.region M c s, ⟪roundGradient (F s) q, roundGradient g q⟫_ℝ ∂μHE[n + 1]) = 0 := by
    let D := Separation.region M c s
    obtain ⟨O, hO, hOpen⟩ := hc.region_open hM (!s)
    have hRegion : Separation.region M c (!s) = unitSphere n ∩ O := by
      rw [unitSphere_eq_sphere]
      exact hOpen
    have hDiss : Disjoint (unitSphere n ∩ O) D := by
      rw [← hRegion]
      cases s
      · exact (Separation.region_disjoint M c).symm
      · exact Separation.region_disjoint M c
    have hCoer := side_variations_coercive (hc.region_measurable hM s) hO
      (hRegion ▸ (hc.region_connected hM (!s)).nonempty) hDiss
    have hSupported : sideSupported D g := by
      unfold sideSupported
      rwa [unitSphere_eq_sphere]
    have hW := harmonicSideJet_weak hCoer a ha hg hSupported
    rw [(hJet s).1] at hW
    rw [← sideMeasure_eq_restrict ((Separation.region_subset M c s).trans sdiff_subset)]
    refine (integral_congr_ae ?_).trans hW
    filter_upwards [sideGradientL2_sideJetL2_ae (D := D) (F s) (hF s)] with q hq
    rw [hq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s q hq
    have hq1 : ‖q‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hClosedSphere s hq
    have hnz : q ≠ 0 := fun h => by simp [h] at hq1
    exact contDiffAt_radialExtension hnz (hF s).contDiffAt
  · exact fun s q => fderiv_radialExtension_self (F s) q
  · exact radialExtension_harmonic_of_weak hM hc (fun s _ _ => (hF s).contDiffAt) hWeak
  · intro s q hq
    exact (radialExtension_eq_on_unit (F s) (hM.2.2.1 q hq)).trans ((hJet s).2 hq)

/-- A scalar smooth representative of each weak side solution yields the classical
radially constant representatives, with the original boundary trace. -/
theorem classical_sides_of_ae_valueSlot (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c)
    {a : LocalAmbient n → ℝ} (ha : ContDiff ℝ ∞ a)
    (hRep : ∀ s, ∃ F : LocalAmbient n → ℝ, ∃ hF : ContDiff ℝ ∞ F,
      ∀ᵐ q ∂sideMeasure (Separation.region M c s),
        valueSlot (harmonicSideJet (Separation.region M c s) a ha q) = F q) :
    ∃ u : Bool → LocalAmbient n → ℝ,
      (∀ s q, q ∈ closure (Separation.region M c s) → ContDiffAt ℝ ∞ (u s) q) ∧
      (∀ s q, fderiv ℝ (u s) q q = 0) ∧
      (∀ s q, q ∈ Separation.region M c s → Laplacian.laplacian (u s) q = 0) ∧
      (∀ s, EqOn (u s) a M) := by
  choose F hF hValue using hRep
  exact ⟨radialExtension ∘ F, radial_sides_of_ae_valueSlot hM hc ha hF hValue⟩

/-- Two-sided Reilly for the actual variational extensions, given their smooth scalar representatives. -/
theorem variational_twoSided_reilly_of_ae_valueSlot (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c)
    {a : LocalAmbient n → ℝ} (ha : ContDiff ℝ ∞ a)
    (hRep : ∀ s, ∃ F : LocalAmbient n → ℝ, ∃ hF : ContDiff ℝ ∞ F,
      ∀ᵐ q ∂sideMeasure (Separation.region M c s),
        valueSlot (harmonicSideJet (Separation.region M c s) a ha q) = F q) :
    ∃ (u : Bool → LocalAmbient n → ℝ) (b : LocalAmbient n → ℝ),
      ContDiff ℝ ∞ b ∧ EqOn b (sphereTraceCharge M c u) M ∧
      (∫ q in sphere 0 1 \ M,
        glueSphereRegions M c (fun s y => ‖gradient (u s) y‖ ^ 2) q ∂μHE[n + 1]) =
        ∫ q in M, a q * b q ∂μHE[n] ∧
      (∫ q in sphere 0 1 \ M,
        glueSphereRegions M c (sphereHessianSquared ∘ u) q ∂μHE[n + 1]) =
        2 * dirichletForm M a b - (n : ℝ) * (∫ q in M, a q * b q ∂μHE[n]) := by
  obtain ⟨u, hu, hRad, hHar, hTr⟩ := classical_sides_of_ae_valueSlot hM hc ha hRep
  exact ⟨u, classical_twoSided_reilly hM hc ha hu
    (fun s _ _ => Eventually.of_forall (hRad s)) hHar hTr⟩

/-- The strict Choi–Wang inequality for an actual positive eigenfunction trace,
given the smooth scalar representatives of its weak harmonic extensions. -/
theorem variational_eigenvalue_gt_half_of_ae_valueSlot
    (hn : 0 < n) (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c)
    {a : LocalAmbient n → ℝ} {lam : ℝ} (ha : ContDiff ℝ ∞ a)
    (hlam : 0 < lam) (hNonzero : ∃ q ∈ M, a q ≠ 0)
    (hEigen : Green.IsLaplacian M a (fun q => -lam * a q))
    (hRep : ∀ s, ∃ F : LocalAmbient n → ℝ, ∃ hF : ContDiff ℝ ∞ F,
      ∀ᵐ q ∂sideMeasure (Separation.region M c s),
        valueSlot (harmonicSideJet (Separation.region M c s) a ha q) = F q) :
    (n : ℝ) / 2 < lam := by
  obtain ⟨u, hu, hRad, hHar, hTr⟩ := classical_sides_of_ae_valueSlot hM hc ha hRep
  exact classical_twoSided_eigenvalue_gt_half hn hM hc ha hlam hNonzero hEigen hu
    (fun s _ _ => Eventually.of_forall (hRad s)) hHar hTr

end

end YauGap.Geometry
