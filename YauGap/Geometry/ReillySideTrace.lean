module

public import YauGap.Geometry.ReillySideJet
public import YauGap.Green.Extension

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Harmonic YauGap.Regularity

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Separation.Round n → Bool}

/-- Stokes on a single actual region with the coherent outward sign. -/
theorem integral_sphereRegion_stokes (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c) (s : Bool)
    {Y : LocalAmbient n → LocalAmbient n} (hY : ContDiff ℝ ∞ Y)
    (hTan : ∀ q, ‖q‖ = 1 → ⟪q, Y q⟫_ℝ = 0) :
    (∫ q in Separation.region M c s, sphereDivergence Y q ∂μHE[n + 1]) =
      (if s then -1 else 1) * ∫ q in M, ⟪Y q, outwardSphereNormal M c q⟫_ℝ ∂μHE[n] := by
  let B : Bool → LocalAmbient n → LocalAmbient n := fun t => if t = s then Y else 0
  have hB : ∀ t, ContDiff ℝ ∞ (B t) := by
    intro t
    by_cases ht : t = s
    · simpa [B, ht] using hY
    · rw [show B t = 0 by simp [B, ht]]
      change ContDiff ℝ ∞ (fun _ : LocalAmbient n => (0 : LocalAmbient n))
      exact contDiff_const
  have hBt : ∀ t q, ‖q‖ = 1 → ⟪q, B t q⟫_ℝ = 0 := by
    intro t q hq
    by_cases ht : t = s <;> simp [B, ht, hTan q hq]
  have hI := integral_sphereRegions_stokes hM hc
    (fun t q _ => (hB t).contDiffAt) hBt (g := fun _ => 1) contDiff_const
  have hconst : fderiv ℝ (fun _ : LocalAmbient n => (1 : ℝ)) = 0 := by
    funext q
    exact (hasFDerivAt_const (𝕜 := ℝ) 1 q).fderiv
  simp only [sphereDivergenceTest, hconst, Pi.zero_apply, zero_apply, add_zero,
    one_mul] at hI
  let T := glueSphereRegions M c (sphereDivergence ∘ B)
  change (∫ q in sphere 0 1 \ M, T q ∂μHE[n + 1]) =
    ∫ q in M, sphereRegionJump M c B q ∂μHE[n] at hI
  have hSub := Separation.region_subset M c s
  have hMeas : MeasurableSet (sphere (0 : LocalAmbient n) 1 \ M) :=
    isClosed_sphere.measurableSet.diff hM.1.measurableSet
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hMeas hSub] at hI
  · have hEq : EqOn T (sphereDivergence Y) (Separation.region M c s) := by
      intro q hq
      rw [show T q = sphereDivergence (B s) q from eqOn_glueSphereRegions (sphereDivergence ∘ B) s hq]
      simp [B]
    rw [setIntegral_congr_fun (hc.region_measurable hM s) hEq] at hI
    rw [hI, ← integral_const_mul]
    apply setIntegral_congr_fun hM.1.measurableSet
    intro q _
    cases s <;> simp [sphereRegionJump, B]
  · intro q hq
    have hOther : q ∈ Separation.region M c (!s) := by
      have hU := hq.1
      rw [← Separation.region_union M c] at hU
      cases s
      · exact hU.resolve_left hq.2
      · exact hU.resolve_right hq.2
    have hB0 : B (!s) = 0 := by cases s <;> simp [B]
    rw [show T q = sphereDivergence (B (!s)) q from
      eqOn_glueSphereRegions (sphereDivergence ∘ B) (!s) hOther, hB0]
    exact sphereDivergence_eq_zero_of_eventually_zero (Eventually.of_forall fun _ => rfl)

/-- The chosen geometric unit normal has a smooth, sphere-tangent ambient extension. -/
theorem exists_smooth_tangent_outwardSphereNormal (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c) :
    ∃ Y : LocalAmbient n → LocalAmbient n, ContDiff ℝ ∞ Y ∧
      (∀ q, ‖q‖ = 1 → ⟪q, Y q⟫_ℝ = 0) ∧ EqOn Y (outwardSphereNormal M c) M := by
  have hComp (i : Fin (n + 2)) : Green.SmoothAlong M
      (fun q => ⟪coordinateVector i, outwardSphereNormal M c q⟫_ℝ) := by
    intro U X hPatch x hx
    have hXm : X x ∈ M := Area.patch_image_subset hPatch Subset.rfl (mem_image_of_mem X hx)
    obtain ⟨N, hN, hLocal⟩ := exists_ambient_outwardSphereNormal hM hc hXm
    have hU := hPatch.1.mem_nhds hx
    have hX := hPatch.2.1.contDiffAt hU
    apply ContDiffAt.contDiffWithinAt
    apply (((innerSL ℝ (coordinateVector i)).contDiff.contDiffAt.comp _ hN).comp x hX).congr_of_eventuallyEq
    filter_upwards [hU, hX.continuousAt.tendsto.eventually hLocal] with y hy hNy
    have hYm : X y ∈ M := Area.patch_image_subset hPatch Subset.rfl (mem_image_of_mem X hy)
    simp [hNy hYm]
  choose G hG he using fun i => Green.exists_extension hM (hComp i)
  let N : LocalAmbient n → LocalAmbient n := fun q => ∑ i, G i q • coordinateVector i
  have hN : ContDiff ℝ ∞ N :=
    ContDiff.sum (fun i _ => (hG i).smul contDiff_const)
  have hNM : EqOn N (outwardSphereNormal M c) M := by
    intro q hq
    change (∑ i, G i q • coordinateVector i) = _
    simp_rw [fun i => he i hq]
    exact (EuclideanSpace.basisFun (Fin (n + 2)) ℝ).sum_repr' _
  let Y := fun q => roundProjection q (N q)
  have hY : ContDiff ℝ ∞ Y :=
    hN.sub ((hN.inner ℝ contDiff_id).smul contDiff_id)
  refine ⟨Y, hY, ?_, ?_⟩
  · intro q hq
    change ⟪q, N q - ⟪N q, q⟫_ℝ • q⟫_ℝ = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hq, one_pow, mul_one, real_inner_comm q (N q), sub_self]
  · intro q hq
    have hOrth := Submodule.mem_orthogonal_singleton_iff_inner_right.mp
      (outwardSphereNormal_spec hM hc hq).2.2.1
    change N q - ⟪N q, q⟫_ℝ • q = _
    rw [hNM hq, real_inner_comm q (outwardSphereNormal M c q), hOrth, zero_smul, sub_zero]


/-- An ambient smooth representative of a side jet in the prescribed affine
Dirichlet class has the prescribed trace pointwise on the hypersurface. -/
theorem eqOn_of_sideJet_same_trace (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c) (s : Bool)
    {f F : LocalAmbient n → ℝ} (hf : ContDiff ℝ ∞ f) (hF : ContDiff ℝ ∞ F)
    (hTrace : sideJetL2 (Separation.region M c s) F hF -
      sideJetL2 (Separation.region M c s) f hf ∈ sideVariations (Separation.region M c s)) :
    EqOn F f M := by
  let D := Separation.region M c s
  have hDS : D ⊆ sphere (0 : LocalAmbient n) 1 :=
    (Separation.region_subset M c s).trans sdiff_subset
  have hMS : M ⊆ unitSphere n := fun q hq => hM.2.2.1 q hq
  have hMD : Disjoint M D :=
    Set.disjoint_left.mpr fun _ hq hqD => (Separation.region_subset M c s hqD).2 hq
  obtain ⟨u, hu, he, hLim⟩ := exists_smooth_approximants_of_same_trace hMS hMD f hf hTrace
  obtain ⟨N, hN, hNt, hNM⟩ := exists_smooth_tangent_outwardSphereNormal hM hc
  let Y := fun q => (F q - f q) • N q
  have hY : ContDiff ℝ ∞ Y := (hF.sub hf).smul hN
  have hYt q (hq : ‖q‖ = 1) : ⟪q, Y q⟫_ℝ = 0 := by
    simp [Y, real_inner_smul_right, hNt q hq]
  let J := fun q => ⟪Y q, outwardSphereNormal M c q⟫_ℝ
  have hJ : ContinuousOn J M := hY.continuous.continuousOn.inner
    (continuousOn_outwardSphereNormal hM hc)
  let sign : ℝ := if s then -1 else 1
  have hSign : sign ≠ 0 := by cases s <;> simp [sign]
  have hFlux (v : LocalAmbient n → ℝ) (hv : ContDiff ℝ ∞ v) :
      sphereJetPairing D hY hY.continuous (sideJetL2 D v hv) =
        sign * ∫ q, v q * J q ∂surfaceMeasure M := by
    rw [sphereJetPairing_smooth hY hY.continuous hYt (fun _ _ _ _ => rfl) hDS hv]
    have hV := integral_sphereRegion_stokes hM hc s (Y := fun q => v q • Y q) (hv.smul hY)
      (fun q hq => by simp [real_inner_smul_right, hYt q hq])
    simpa only [surfaceMeasure, real_inner_smul_left, J, sign] using hV
  have hLimFlux : sphereJetPairing D hY hY.continuous (sideJetL2 D F hF) =
      sign * ∫ q, f q * J q ∂surfaceMeasure M := by
    apply sphereJetPairing_limit hY hY.continuous hLim
    intro j
    rw [hFlux]
    congr 1
    exact setIntegral_congr_fun hM.1.measurableSet fun q hq => by rw [he j hq]
  rw [hFlux, mul_right_inj' hSign] at hLimFlux
  have hI (v : LocalAmbient n → ℝ) (hv : Continuous v) :
      Integrable (fun q => v q * J q) (surfaceMeasure M) :=
    surface_integrable_of_continuousOn hM (hv.continuousOn.mul hJ)
  have hZero : (∫ q, F q * J q - f q * J q ∂surfaceMeasure M) = 0 := by
    rw [integral_sub (hI F hF.continuous) (hI f hf.continuous), hLimFlux, sub_self]
  have hMass : surfaceMass M (fun q => F q - f q) = 0 := by
    unfold surfaceMass surfaceMeasure at *
    rw [← hZero]
    apply setIntegral_congr_fun hM.1.measurableSet
    intro q hq
    have hNorm := (outwardSphereNormal_spec hM hc hq).1
    have hJq : J q = F q - f q := by
      change ⟪(F q - f q) • N q, outwardSphereNormal M c q⟫_ℝ = _
      rw [hNM hq, real_inner_smul_left, real_inner_self_eq_norm_sq, hNorm, one_pow, mul_one]
    change (F q - f q) ^ 2 = F q * J q - f q * J q
    rw [hJq]
    ring
  intro q hq
  by_contra h
  exact (ne_of_gt (surfaceMass_pos hM (hF.continuous.sub hf.continuous) hq (sub_ne_zero.mpr h))) hMass

/-- A smooth scalar side representative of the variational solution recovers the full
weak jet and its prescribed boundary trace. -/
theorem harmonicSideJet_eq_sideJetL2_of_ae_valueSlot (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c) (s : Bool)
    {f F : LocalAmbient n → ℝ} (hf : ContDiff ℝ ∞ f) (hF : ContDiff ℝ ∞ F)
    (hValue : ∀ᵐ q ∂sideMeasure (Separation.region M c s),
      valueSlot (harmonicSideJet (Separation.region M c s) f hf q) = F q) :
    harmonicSideJet (Separation.region M c s) f hf =
      sideJetL2 (Separation.region M c s) F hF ∧ EqOn F f M := by
  let D := Separation.region M c s
  have hMD : Disjoint M D :=
    Set.disjoint_left.mpr fun _ hq hqD => (Separation.region_subset M c s hqD).2 hq
  have hTrace : harmonicSideJet D f hf - sideJetL2 D f hf ∈ sideVariations D :=
    harmonicSideJet_same_trace f hf
  obtain ⟨u, hu, _, hLim⟩ := exists_smooth_approximants_of_same_trace
    (fun q hq => hM.2.2.1 q hq) hMD f hf hTrace
  obtain ⟨O, hO, he⟩ := hc.region_open hM s
  have hJet : harmonicSideJet D f hf = sideJetL2 D F hF :=
    sideJet_eq_of_ae_valueSlot hO he hLim hF hValue
  refine ⟨hJet, eqOn_of_sideJet_same_trace hM hc s hf hF ?_⟩
  rwa [← hJet]

end

end YauGap.Geometry
