module

public import YauGap.Definitions
public import YauGap.Geometry.ReillySphereCollar
public import YauGap.Geometry.ReillyCollarFace

@[expose] public section

open scoped ContDiff Topology
open Filter Function Set

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

/-- Near a point of an embedded spherical hypersurface, the hypersurface is exactly
the zero set of the transverse coordinate of the normal strip. -/
theorem exists_patch_sphericalNormalStrip_coordinates
    {M : Set (LocalAmbient n)} {U : Set (LocalModel n)}
    {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hPatch : Patch M U X) (hu : x ∈ U) (hM : ∀ y ∈ M, ‖y‖ = 1) :
    ∃ (ν : LocalModel n → LocalAmbient n) (Y : LocalAmbient n → LocalModel n × ℝ),
      ContDiffAt ℝ ∞ (sphericalNormalStrip X ν) (x, (0 : ℝ)) ∧
      ContDiffAt ℝ ∞ Y (X x) ∧ Y (X x) = (x, 0) ∧
      (∀ᶠ p in 𝓝 (x, (0 : ℝ)), Y (sphericalNormalStrip X ν p) = p ∧
        ‖sphericalNormalStrip X ν p‖ = 1 ∧ (sphericalNormalStrip X ν p ∈ M ↔ p.2 = 0)) ∧
      (∀ᶠ y in 𝓝 (X x), ‖y‖ = 1 →
        sphericalNormalStrip X ν (Y y) = y ∧ (y ∈ M ↔ (Y y).2 = 0)) ∧
      (∀ᶠ p in 𝓝 (x, (0 : ℝ)), ContDiffAt ℝ ∞ (sphericalNormalStrip X ν) p ∧
        Injective (fderiv ℝ (sphericalNormalStrip X ν) p)) ∧
      (∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ ν u ∧ ‖ν u‖ = 1 ∧ ν u ∈ sphericalNormalSpace X u) := by
  rcases hPatch with ⟨hOpen, hX, hImm, hEmb, V, hV, hXV⟩
  have hXU (u : LocalModel n) (hu : u ∈ U) : X u ∈ M ∩ V := by
    rw [← hXV]
    exact ⟨u, hu, rfl⟩
  have hU : ∀ᶠ u in 𝓝 x, u ∈ U := hOpen.mem_nhds hu
  have hS : ∀ᶠ u in 𝓝 x, ‖X u‖ = 1 := hU.mono fun y hy => hM (X y) (hXU y hy).1
  have hXsmooth : ∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ X u :=
    hU.mono fun u hu => hX.contDiffAt (hOpen.mem_nhds hu)
  obtain ⟨ν, Y, hF, hY, hYx, hleft, hright, hnorm, hzero, hFimm, hsmooth⟩ :=
    exists_sphericalNormalStrip_coordinates_with_regular_neighborhood
      hXsmooth.self_of_nhds hS (hU.mono hImm)
  obtain ⟨hFsmooth, hνnear⟩ := hsmooth hXsmooth
  let F := sphericalNormalStrip X ν
  have hF₀ : F (x, 0) = X x := hzero x
  have hleftZero : ∀ᶠ u in 𝓝 x, Y (X u) = (u, 0) := by
    have ht : Tendsto (fun u : LocalModel n => (u, (0 : ℝ))) (𝓝 x) (𝓝 (x, (0 : ℝ))) :=
      (continuous_id.prodMk continuous_const).continuousAt
    simpa only [hzero, id_eq] using ht.eventually hleft
  obtain ⟨A, hA, hAopen, hxA⟩ := mem_nhds_iff.mp hleftZero
  obtain ⟨B, hB, hAB⟩ := hEmb.isInducing.isOpen_iff.mp
    (hAopen.preimage continuous_subtypeVal : IsOpen ((Subtype.val : U → LocalModel n) ⁻¹' A))
  have hXB : X x ∈ B := by
    have hx' : (⟨x, hu⟩ : U) ∈ (Subtype.val : U → LocalModel n) ⁻¹' A := hxA
    rw [← hAB] at hx'
    exact hx'
  have hzeroM : ∀ᶠ y in 𝓝 (X x), y ∈ M → (Y y).2 = 0 := by
    filter_upwards [hB.mem_nhds hXB, hV.mem_nhds (hXU x hu).2] with y hyB hyV
    intro hyM
    have hy : y ∈ X '' U := by rw [hXV]; exact ⟨hyM, hyV⟩
    obtain ⟨u, hu, rfl⟩ := hy
    have hu' : (⟨u, hu⟩ : U) ∈ (U.domRestrict X) ⁻¹' B := hyB
    rw [hAB] at hu'
    rw [show Y (X u) = (u, 0) from hA hu']
  have hYt : Tendsto Y (𝓝 (X x)) (𝓝 (x, (0 : ℝ))) := by
    rw [← hYx]
    exact hY.continuousAt
  have hfirst : ∀ᶠ y in 𝓝 (X x), (Y y).1 ∈ U :=
    (continuous_fst.continuousAt (x := (x, (0 : ℝ))).tendsto.comp hYt).eventually hU
  have hright' : ∀ᶠ y in 𝓝 (X x), ‖y‖ = 1 → F (Y y) = y ∧ (y ∈ M ↔ (Y y).2 = 0) := by
    filter_upwards [hright, hzeroM, hfirst] with y hy hMy hyU
    intro hunit
    refine ⟨hy hunit, hMy, ?_⟩
    intro hzeroY
    have hp : Y y = ((Y y).1, 0) := Prod.ext rfl hzeroY
    have he := hy hunit
    rw [hp, hzero] at he
    rw [← he]
    exact (hXU _ hyU).1
  refine ⟨ν, Y, hF, hY, hYx, ?_, hright', hFsmooth.and hFimm, hνnear⟩
  have hFt : Tendsto F (𝓝 (x, (0 : ℝ))) (𝓝 (X x)) := by
    rw [← hF₀]
    exact hF.continuousAt
  filter_upwards [hleft, hnorm, hFt.eventually hright'] with p hp hn hR
  have h' := (hR hn).2
  change Y (F p) = p at hp
  rw [hp] at h'
  exact ⟨hp, hn, h'⟩

/-- A regular Euclidean parameter chart of the sphere in which a given embedded
hypersurface is the coordinate hyperplane `z i = 0`. -/
theorem exists_regular_euclideanSphericalNormalStrip
    {M : Set (LocalAmbient n)} {U : Set (LocalModel n)}
    {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hPatch : Patch M U X) (hu : x ∈ U) (hM : ∀ y ∈ M, ‖y‖ = 1) (i : Fin (n + 1)) :
    ∃ (ν : LocalModel n → LocalAmbient n) (Y : LocalAmbient n → LocalModel n × ℝ)
      (O : Set (LocalModel (n + 1))),
      coordinateFaceLift i 0 x ∈ O ∧ Area.Regular O (euclideanSphericalNormalStrip X ν i) ∧
      ContDiffAt ℝ ∞ Y (X x) ∧
      (∀ z ∈ O, Y (euclideanSphericalNormalStrip X ν i z) = coordinateFaceSplit i z ∧
        ‖euclideanSphericalNormalStrip X ν i z‖ = 1 ∧
        (euclideanSphericalNormalStrip X ν i z ∈ M ↔ z i = 0)) ∧
      (∀ᶠ y in 𝓝 (X x), ‖y‖ = 1 →
        (coordinateFaceSplit i).symm (Y y) ∈ O ∧
        euclideanSphericalNormalStrip X ν i ((coordinateFaceSplit i).symm (Y y)) = y ∧
        (y ∈ M ↔ (Y y).2 = 0)) ∧
      (∀ᶠ u in 𝓝 x, ContDiffAt ℝ ∞ ν u ∧ ‖ν u‖ = 1 ∧ ν u ∈ sphericalNormalSpace X u) := by
  obtain ⟨ν, Y, _, hY, hYx, hleft, hright, hreg, hν⟩ :=
    exists_patch_sphericalNormalStrip_coordinates hPatch hu hM
  let F := sphericalNormalStrip X ν
  let e := coordinateFaceSplit i
  let x₀ := coordinateFaceLift i 0 x
  have hx₀ : e x₀ = (x, 0) := coordinateFaceSplit_coordinateFaceLift i 0 x
  obtain ⟨O, hO, hOopen, hxO⟩ := mem_nhds_iff.mp (hleft.and hreg)
  let V := e ⁻¹' O
  have hV : x₀ ∈ V := by exact show e x₀ ∈ O by rwa [hx₀]
  have hVopen : IsOpen V := hOopen.preimage e.continuous
  have hInverse (z : LocalModel (n + 1)) (hz : z ∈ V) : Y (F (e z)) = e z := (hO hz).1.1
  refine ⟨ν, Y, V, hV, ⟨hVopen, ?_, ?_, ?_⟩, hY, ?_, ?_, hν⟩
  · intro z hz
    exact (((hO hz).2.1).comp z e.contDiff.contDiffAt).contDiffWithinAt
  · intro z hz
    have hD : HasFDerivAt e e.toContinuousLinearMap z := e.hasFDerivAt
    have hF := ((hO hz).2.1).differentiableAt (by simp)
    rw [euclideanSphericalNormalStrip, fderiv_comp z hF hD.differentiableAt, hD.fderiv]
    exact (hO hz).2.2.comp e.injective
  · intro z hz w hw h
    exact e.injective ((hInverse z hz).symm.trans ((congrArg Y h).trans (hInverse w hw)))
  · intro z hz
    exact ⟨hInverse z hz, (hO hz).1.2.1, (hO hz).1.2.2⟩
  · have hYt : Tendsto Y (𝓝 (X x)) (𝓝 (x, (0 : ℝ))) := by
      rw [← hYx]
      exact hY.continuousAt
    filter_upwards [hright, hYt.eventually (hOopen.mem_nhds hxO)] with y hy hyO
    intro hyS
    obtain ⟨hFy, hMy⟩ := hy hyS
    change e (e.symm (Y y)) ∈ O ∧ F (e (e.symm (Y y))) = y ∧ _
    rw [e.apply_symm_apply]
    exact ⟨hyO, hFy, hMy⟩

end

end YauGap.Geometry
