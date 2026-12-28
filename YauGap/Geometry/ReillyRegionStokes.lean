module

public import YauGap.Geometry.ReillyOutwardNormal
public import YauGap.Geometry.ReillyPiecewiseStokes
public import YauGap.Poincare.Surface

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Separation.Round n → Bool}

/-- Two functions glued on the complementary regions of the sphere. -/
def glueSphereRegions {F : Type*} (M : Set (LocalAmbient n)) (c : Separation.Round n → Bool)
    (B : Bool → LocalAmbient n → F) : LocalAmbient n → F := by
  classical
  exact (Separation.region M c false).piecewise (B false) (B true)

theorem eqOn_glueSphereRegions {F : Type*} (B : Bool → LocalAmbient n → F) (s : Bool) :
    EqOn (glueSphereRegions M c B) (B s) (Separation.region M c s) := by
  classical
  intro q hq
  cases s
  · simp [glueSphereRegions, hq]
  · have h : q ∉ Separation.region M c false := fun h =>
      Set.disjoint_left.mp (Separation.region_disjoint M c) h hq
    simp [glueSphereRegions, h]

/-- The outward flux sum for the two regions. -/
def sphereRegionJump (M : Set (LocalAmbient n)) (c : Separation.Round n → Bool)
    (B : Bool → LocalAmbient n → LocalAmbient n) (q : LocalAmbient n) : ℝ :=
  ⟪B false q - B true q, outwardSphereNormal M c q⟫_ℝ

/-- Continuous functions up to the boundary of each spherical region are integrable
when glued across their common interface. -/
theorem integrableOn_glueSphereRegions {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hM : Hypersurface M) (hc : Separation.GlobalSides (Separation.wall M) c)
    {B : Bool → LocalAmbient n → F}
    (hB : ∀ s, ContinuousOn (B s) (closure (Separation.region M c s))) :
    IntegrableOn (glueSphereRegions M c B) (sphere 0 1 \ M) μHE[n + 1] := by
  let S := sphere (0 : LocalAmbient n) 1
  have hμ : (μHE[n + 1] : Measure (LocalAmbient n)) S ≠ ⊤ := measure_unitSphere_ne_top
  have hI (s : Bool) : IntegrableOn (glueSphereRegions M c B) (Separation.region M c s) μHE[n + 1] := by
    let D := Separation.region M c s
    have hDS : D ⊆ S := (Separation.region_subset M c s).trans sdiff_subset
    have hCS : closure D ⊆ S := closure_minimal hDS isClosed_sphere
    have hC : IsCompact (closure D) := (isCompact_sphere _ _).of_isClosed_subset isClosed_closure hCS
    have hDM := hc.region_measurable hM s
    have hDμ : (μHE[n + 1] : Measure (LocalAmbient n)) D ≠ ⊤ :=
      ne_top_of_le_ne_top hμ (measure_mono hDS)
    exact ((hB s).integrableOn_of_subset_isCompact hC hDM subset_closure hDμ).congr_fun
      (eqOn_glueSphereRegions B s).symm hDM
  rw [← Separation.region_union M c]
  exact (hI false).union (hI true)

private theorem integrableOn_sphereRegionJump (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c)
    {B : Bool → LocalAmbient n → LocalAmbient n}
    (hB : ∀ s, ContinuousOn (B s) (closure (Separation.region M c s))) :
    IntegrableOn (sphereRegionJump M c B) M μHE[n] := by
  have hMC (s : Bool) : M ⊆ closure (Separation.region M c s) := by
    rw [hc.region_closure hM s]
    exact subset_union_right
  have hCont : ContinuousOn (sphereRegionJump M c B) M :=
    (((hB false).mono (hMC false)).sub ((hB true).mono (hMC true))).inner
      (continuousOn_outwardSphereNormal hM hc)
  exact surface_integrable_of_continuousOn hM hCont

/-- The two regions give actual smooth field representatives and the outward jump
in every sufficiently small normal box. -/
theorem sphereInterfaceFieldChart_of_regions (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c)
    {B : Bool → LocalAmbient n → LocalAmbient n}
    (hB : ∀ s q, q ∈ closure (Separation.region M c s) → ContDiffAt ℝ ∞ (B s) q)
    (hTan : ∀ s q, ‖q‖ = 1 → ⟪q, B s q⟫_ℝ = 0)
    {q : LocalAmbient n} (hq : q ∈ M) :
    Nonempty (SphereInterfaceFieldChart M (glueSphereRegions M c B)
      (glueSphereRegions M c (sphereDivergence ∘ B)) (sphereRegionJump M c B) q) := by
  obtain ⟨U, X, hPatch, x, hx, rfl⟩ := hM.2.2.2.1 q hq
  let i := Fin.last n
  obtain ⟨ν, _, O, a, b, V, hab, ha, hb, hV, hqV, hReg, hSub, hF, _, _, _, _, _, hν, hCover⟩ :=
    exists_sphericalInterface_box hPatch hx hM.2.2.1 i (A := univ) univ_mem
  let F := euclideanSphericalNormalStrip X ν i
  obtain ⟨s, hL, hR, hCL, hCR⟩ :=
    normalCoordinateBox_regions hM hc ⟨hq, hqV⟩ hV i hab ha hb hReg hSub hF hCover
  refine ⟨{
    X := F
    O := O
    a := a
    b := b
    i := i
    V := V
    leftField := B s
    rightField := B (!s)
    ordered := fun j => (hab j).le
    lower := ha
    upper := hb
    openV := hV
    memV := hqV
    regular := hReg
    box_subset := hSub
    interface := hF
    covers := hCover
    smooth_left := fun y hy => hB s y (hCL hy)
    smooth_right := fun y hy => hB (!s) y (hCR hy)
    tangent_left := hTan s
    tangent_right := hTan (!s)
    field_left := (eqOn_glueSphereRegions B s).mono hL
    field_right := (eqOn_glueSphereRegions B (!s)).mono hR
    divergence_left := (eqOn_glueSphereRegions (sphereDivergence ∘ B) s).mono hL
    divergence_right := (eqOn_glueSphereRegions (sphereDivergence ∘ B) (!s)).mono hR
    jump := ?_ }⟩
  rintro _ ⟨u, hu, rfl⟩
  let p := coordinateFaceLift i 0 u
  have hp : p ∈ closedCoordinateBox a b := mapsTo_coordinateFaceLift_box ⟨ha.le, hb.le⟩ hu
  have hpSplit : coordinateFaceSplit i p = (u, 0) := coordinateFaceSplit_coordinateFaceLift i 0 u
  have hpi : p i = 0 := by
    have hh := congrArg Prod.snd hpSplit
    change (coordinateFaceSplit i p).2 = 0 at hh
    rwa [coordinateFaceSplit_apply_snd] at hh
  have hFu : F p = X u := euclideanSphericalNormalStrip_zero X ν i u
  have huM : X u ∈ M := hFu ▸ (hF p (hSub hp)).2.mpr hpi
  have huN := hν p hp
  rw [hpSplit] at huN
  have hXsmooth := hPatch.2.1.contDiffAt (hPatch.1.mem_nhds huN.1)
  have hFaceL := chartBoxCoordinateFlux_normalStrip_zero (W := B s) (hXsmooth.of_le (by simp))
    (huN.2.1.of_le (by simp)) (hPatch.2.2.1 u huN.1) huN.2.2.1 huN.2.2.2 hReg
    ((closedCoordinateBox_lower_split_subset hb.le).trans hSub) (mem_closedCoordinateBox_lower_split hp hpi.le)
  have hFaceR := chartBoxCoordinateFlux_normalStrip_zero (W := B (!s)) (hXsmooth.of_le (by simp))
    (huN.2.1.of_le (by simp)) (hPatch.2.2.1 u huN.1) huN.2.2.1 huN.2.2.2 hReg
    ((closedCoordinateBox_upper_split_subset ha.le).trans hSub) (mem_closedCoordinateBox_upper_split hp hpi.ge)
  have hArc := normalArcs_enter_regions_of_closedHalves hp ha hb hCL hCR
    (hc.region_closure hM s) (hc.region_closure hM (!s)) (fun z hz => (hF z (hSub hz)).2)
  rw [hpSplit] at hArc
  have hSign := isOutwardSphereNormal_of_normalArcs hPatch huN.1 huN.2.2.1 huN.2.2.2 hArc.1 hArc.2
  have hNSpec := outwardSphereNormal_spec hM hc huM
  change sphereRegionJump M c B (F p) =
    chartBoxCoordinateFlux F (B s) a (update b i 0) i (F p) -
      chartBoxCoordinateFlux F (B (!s)) (update a i 0) b i (F p)
  rw [hFu, hFaceL, hFaceR, sphereRegionJump, inner_sub_left]
  cases s
  · rw [outwardSphereNormal_unique hM (Separation.region_disjoint M c) huM hNSpec hSign]
    rfl
  · rw [outwardSphereNormal_unique hM (Separation.region_disjoint M c) huM hNSpec hSign.neg]
    simp only [Bool.not_true, inner_neg_right]
    ring

/-- Global Stokes on the separated sphere for tangent fields smooth up to each
side's boundary, with the geometric outward flux sum on the hypersurface. -/
theorem integral_sphereRegions_stokes (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c)
    {B : Bool → LocalAmbient n → LocalAmbient n}
    (hB : ∀ s q, q ∈ closure (Separation.region M c s) → ContDiffAt ℝ ∞ (B s) q)
    (hTan : ∀ s q, ‖q‖ = 1 → ⟪q, B s q⟫_ℝ = 0)
    {g : LocalAmbient n → ℝ} (hg : ContDiff ℝ ∞ g) :
    (∫ y in sphere 0 1 \ M, sphereDivergenceTest (glueSphereRegions M c B)
      (glueSphereRegions M c (sphereDivergence ∘ B)) g y ∂μHE[n + 1]) =
      ∫ y in M, g y * sphereRegionJump M c B y ∂μHE[n] := by
  have hMS : M ⊆ sphere 0 1 := fun y hy => by
    simpa only [mem_sphere, dist_zero_right] using hM.2.2.1 y hy
  have hContB (s : Bool) : ContinuousOn (B s) (closure (Separation.region M c s)) :=
    fun y hy => (hB s y hy).continuousAt.continuousWithinAt
  have hContD (s : Bool) : ContinuousOn (sphereDivergence (B s)) (closure (Separation.region M c s)) :=
    fun y hy => (continuousAt_sphereDivergence_of_contDiffAt ((hB s y hy).of_le (by simp))).continuousWithinAt
  refine integral_piecewiseSphere_stokes hM.1.isClosed hMS (integrableOn_glueSphereRegions hM hc hContB)
    (integrableOn_glueSphereRegions hM hc hContD) (integrableOn_sphereRegionJump hM hc hContB) ?_
    (fun q hq => sphereInterfaceFieldChart_of_regions hM hc hB hTan hq) hg
  intro q hq
  have hq' : q ∈ Separation.region M c false ∪ Separation.region M c true := by
    rw [Separation.region_union]
    exact hq
  have hLocal (s : Bool) (hqs : q ∈ Separation.region M c s) :
      ∃ (A : Set (LocalAmbient n)) (W : LocalAmbient n → LocalAmbient n), IsOpen A ∧ q ∈ A ∧
        (∀ y ∈ (sphere 0 1 \ M) ∩ A, ContDiffAt ℝ ∞ W y) ∧
        (∀ y, ‖y‖ = 1 → ⟪y, W y⟫_ℝ = 0) ∧
        EqOn (glueSphereRegions M c B) W ((sphere 0 1 \ M) ∩ A) ∧
        EqOn (glueSphereRegions M c (sphereDivergence ∘ B)) (sphereDivergence W) ((sphere 0 1 \ M) ∩ A) := by
    obtain ⟨A, hA, hD⟩ := hc.region_open hM s
    have hSub : (sphere 0 1 \ M) ∩ A ⊆ Separation.region M c s := by
      rw [hD]
      exact fun _ h => ⟨h.1.1, h.2⟩
    have hqA : q ∈ A := (show q ∈ sphere 0 1 ∩ A from hD ▸ hqs).2
    exact ⟨A, B s, hA, hqA, fun y hy => hB s y (subset_closure (hSub hy)), hTan s,
      (eqOn_glueSphereRegions B s).mono hSub, (eqOn_glueSphereRegions (sphereDivergence ∘ B) s).mono hSub⟩
  rcases hq' with hq₁ | hq₂
  · exact hLocal false hq₁
  · exact hLocal true hq₂

end

end YauGap.Geometry
