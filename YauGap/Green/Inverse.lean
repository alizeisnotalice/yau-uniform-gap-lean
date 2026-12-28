module

public import YauGap.Geometry.RegularCharts
public import YauGap.RayleighChartMeasure
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Ambient smooth inverses on neighborhoods -/

@[expose] public noncomputable section

namespace YauGap.Green

open Filter Function Set Metric
open scoped Topology ContDiff

variable {n : ℕ} {U : Set (E n)} {M : Set (E (n+2))} {X : E n → E (n+2)}

/-- A smooth left inverse with a single neighborhood valid for every order of
differentiability. The derivative of the square map stays injective near the center. -/
theorem smooth_inverse_near (h : Patch M U X) {x : E n} (hx : x ∈ U) :
    ∃ Y : E (n+2) → E n, (∀ᶠ y in 𝓝 (X x), Y y ∈ U ∧ ContDiffAt ℝ ∞ Y y) ∧
      ∀ᶠ z in 𝓝 x, Y (X z) = z := by
  obtain ⟨S, hS⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (h.2.2.1 x hx)
  let g := S ∘ X
  have hgs : ContDiffOn ℝ ∞ g U := S.contDiff.comp_contDiffOn h.2.1
  have hg := hgs.contDiffAt (h.1.mem_nhds hx)
  have hX := h.2.1.contDiffAt (h.1.mem_nhds hx)
  have hId : S.comp (fderiv ℝ X x) = ContinuousLinearMap.id ℝ (E n) :=
    ContinuousLinearMap.ext hS
  have hD : HasFDerivAt g (ContinuousLinearEquiv.refl ℝ (E n)).toContinuousLinearMap x := by
    change HasFDerivAt g (ContinuousLinearMap.id ℝ (E n)) x
    rw [← hId]
    exact S.comp_hasFDerivAt (hX.differentiableAt (by simp)).hasFDerivAt
  let e := hg.toOpenPartialHomeomorph g hD (by simp)
  have hx' : x ∈ e.source := hg.mem_toOpenPartialHomeomorph_source hD (by simp)
  have hi : Injective (fderiv ℝ g x) := by
    rw [hD.fderiv]
    exact fun _ _ h => h
  have hfd : ContinuousAt (fderiv ℝ g) x :=
    (hgs.continuousOn_fderiv_of_isOpen h.1 (by simp)).continuousAt (h.1.mem_nhds hx)
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ U ∧ Injective (fderiv ℝ g z) :=
    (eventually_mem_set.mpr (h.1.mem_nhds hx)).and
      (hfd.eventually_mem (ContinuousLinearMap.isOpen_injective.mem_nhds hi))
  have htarget : ∀ᶠ w in 𝓝 (S (X x)), e.symm w ∈ U ∧ ContDiffAt ℝ ∞ e.symm w := by
    change ∀ᶠ w in 𝓝 (e x), _
    filter_upwards [e.open_target.mem_nhds (e.map_source hx'), (e.tendsto_symm hx').eventually hnear]
      with w hw hxw
    refine ⟨hxw.1, Geometry.contDiffAt_of_regular_comp
      (hgs.contDiffAt (h.1.mem_nhds hxw.1)) hxw.2 (e.continuousAt_symm hw).tendsto rfl ?_⟩
    exact contDiffAt_id.congr_of_eventuallyEq (e.eventually_right_inverse hw)
  refine ⟨e.symm ∘ S, ?_, e.eventually_left_inverse hx'⟩
  filter_upwards [S.continuous.continuousAt.tendsto.eventually htarget] with y hy
  exact ⟨hy.1, hy.2.comp y S.contDiff.contDiffAt⟩

/-- The local ambient representative of a function given only in surface coordinates. -/
theorem exists_local_representative (h : Patch M U X) {x : E n} (hx : x ∈ U)
    {f : E (n+2) → ℝ} (hf : ContDiffOn ℝ ∞ (f ∘ X) U) :
    ∃ O, IsOpen O ∧ X x ∈ O ∧ ∃ F : E (n+2) → ℝ,
      ContDiffOn ℝ ∞ F O ∧ EqOn F f (M ∩ O) := by
  obtain ⟨Y, hy, hleft⟩ := smooth_inverse_near h hx
  obtain ⟨V, hv, hvo, hXV⟩ := _root_.mem_nhds_iff.mp hy
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (show {z | z ∈ U ∧ Y (X z) = z} ∈ 𝓝 x from inter_mem (h.1.mem_nhds hx) hleft)
  obtain ⟨W, hw, hxW, heq⟩ :=
    exists_open_of_patch_ball h hr (fun _ hz => (hsub hz).1)
  refine ⟨V ∩ W, hvo.inter hw, ⟨hXV, hxW⟩, (f ∘ X) ∘ Y, ?_, ?_⟩
  · intro z hz
    have hY := hv hz.1
    exact ((hf.contDiffAt (h.1.mem_nhds hY.1)).comp z hY.2).contDiffWithinAt
  · rintro z ⟨hzM, _, hzW⟩
    obtain ⟨w, hw, rfl⟩ := heq.symm.subset (show z ∈ M ∩ W from ⟨hzM, hzW⟩)
    exact congrArg (f ∘ X) (hsub hw).2

end YauGap.Green
