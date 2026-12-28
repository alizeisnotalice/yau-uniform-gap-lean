module

public import YauGap.Geometry.ReillyPatchCollar
public import YauGap.Geometry.ReillyChartNeighborhood

@[expose] public section

open scoped ContDiff Topology
open Filter Function Metric Set

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

/-- A normal-coordinate box near an embedded spherical hypersurface point. Its
interior covers a relative sphere neighborhood, with the hypersurface at transverse coordinate zero. -/
theorem exists_sphericalInterface_box
    {M : Set (LocalAmbient n)} {U : Set (LocalModel n)} {X : LocalModel n → LocalAmbient n}
    {x : LocalModel n} (hPatch : Patch M U X) (hu : x ∈ U)
    (hM : ∀ y ∈ M, ‖y‖ = 1) (i : Fin (n + 1))
    {A : Set (LocalAmbient n)} (hA : A ∈ 𝓝 (X x)) :
    ∃ (ν : LocalModel n → LocalAmbient n) (Y : LocalAmbient n → LocalModel n × ℝ)
      (O : Set (LocalModel (n + 1)))
      (a b : Fin (n + 1) → ℝ) (V : Set (LocalAmbient n)),
      let F := euclideanSphericalNormalStrip X ν i
      (∀ j, a j < b j) ∧ a i < 0 ∧ 0 < b i ∧ IsOpen V ∧ X x ∈ V ∧ Area.Regular O F ∧
      WithLp.toLp 2 '' Icc a b ⊆ O ∧
      (∀ p ∈ O, ‖F p‖ = 1 ∧ (F p ∈ M ↔ p i = 0)) ∧
      F '' (WithLp.toLp 2 '' Icc a b) ⊆ A ∧
      ContDiffAt ℝ ∞ ν x ∧ ContDiffAt ℝ ∞ Y (X x) ∧ Y (X x) = (x, 0) ∧
      (∀ p ∈ O, Y (F p) = coordinateFaceSplit i p) ∧
      (∀ p ∈ WithLp.toLp 2 '' Icc a b, (coordinateFaceSplit i p).1 ∈ U ∧
        ContDiffAt ℝ ∞ ν (coordinateFaceSplit i p).1 ∧ ‖ν (coordinateFaceSplit i p).1‖ = 1 ∧
        ν (coordinateFaceSplit i p).1 ∈ sphericalNormalSpace X (coordinateFaceSplit i p).1) ∧
      sphere 0 1 ∩ V ⊆ F '' (WithLp.toLp 2 '' Set.pi univ (fun j => Ioo (a j) (b j))) := by
  obtain ⟨ν, Y, O, hxO, hReg, hY, hF, hRight, hν⟩ :=
    exists_regular_euclideanSphericalNormalStrip hPatch hu hM i
  let F := euclideanSphericalNormalStrip X ν i
  let p₀ := coordinateFaceLift i 0 x
  let e := coordinateFaceSplit i
  let Z := e.symm ∘ Y
  have hp₀ : e p₀ = (x, 0) := coordinateFaceSplit_coordinateFaceLift i 0 x
  have hp₀i : p₀ i = 0 := by
    have h := congrArg Prod.snd hp₀
    change (coordinateFaceSplit i p₀).2 = 0 at h
    rwa [coordinateFaceSplit_apply_snd] at h
  have hF₀ : F p₀ = X x := euclideanSphericalNormalStrip_zero X ν i x
  have hY₀ : Y (X x) = (x, 0) := by rw [← hF₀, (hF p₀ hxO).1, hp₀]
  have hZ : ContinuousAt Z (X x) := e.symm.continuous.continuousAt.comp hY.continuousAt
  have hZ₀ : Z (F p₀) = p₀ := by
    change e.symm (Y (F p₀)) = p₀
    rw [(hF p₀ hxO).1, e.symm_apply_apply]
  have hZright : ∀ᶠ y in 𝓝 (F p₀), y ∈ sphere 0 1 → F (Z y) = y := by
    rw [hF₀]
    exact hRight.mono fun y hy hyS => (hy (by simpa only [mem_sphere, dist_zero_right] using hyS)).2.1
  let G := Prod.fst ∘ e
  have hG : ContinuousAt G p₀ := continuous_fst.continuousAt.comp e.continuous.continuousAt
  have hG₀ : G p₀ = x := congrArg Prod.fst hp₀
  have hGN : Tendsto G (𝓝 p₀) (𝓝 x) := by
    have h := hG.tendsto
    rwa [hG₀] at h
  have hNearU : ∀ᶠ y in 𝓝 p₀, G y ∈ U := hGN.eventually (hPatch.1.mem_nhds hu)
  have hNearν := hGN.eventually hν
  let O' := (O ∩ F ⁻¹' A) ∩ {p | G p ∈ U ∧ ContDiffAt ℝ ∞ ν (G p) ∧ ‖ν (G p)‖ = 1 ∧
    ν (G p) ∈ sphericalNormalSpace X (G p)}
  have hAO : F ⁻¹' A ∈ 𝓝 p₀ := by
    have hN := (hReg.2.1.contDiffAt (hReg.1.mem_nhds hxO)).continuousAt.tendsto
    have hAt : A ∈ 𝓝 (F p₀) := by rwa [hF₀]
    exact hN hAt
  have hO' : O' ∈ 𝓝 p₀ := inter_mem (inter_mem (hReg.1.mem_nhds hxO) hAO) (hNearU.and hNearν)
  obtain ⟨r, hr, V, hV, hqV, hSub, hCover⟩ :=
    exists_coordinateBox_of_local_inverse hO' (hF₀.symm ▸ hZ) hZ₀ hZright
  have hLower : p₀ i - r < 0 := by rw [hp₀i, zero_sub]; exact neg_lt_zero.mpr hr
  have hUpper : 0 < p₀ i + r := by rwa [hp₀i, zero_add]
  refine ⟨ν, Y, O, fun j => p₀ j - r, fun j => p₀ j + r, V, fun _ => by linarith,
    hLower, hUpper, hV, hF₀ ▸ hqV, hReg, ?_, ?_, ?_, hν.self_of_nhds.1, hY, hY₀,
    fun p hp => (hF p hp).1, ?_, hCover⟩
  · exact hSub.trans fun _ h => h.1.1
  · intro p hp
    exact (hF p hp).2
  · rintro _ ⟨p, hp, rfl⟩
    exact (hSub hp).1.2
  · intro p hp
    exact (hSub hp).2

end

end YauGap.Geometry
