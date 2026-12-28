module

public import YauGap.Green.Inverse
public import YauGap.Area.Formula

@[expose] public noncomputable section

open Filter Function Set Metric
open scoped Topology ContDiff

namespace YauGap.Limit

/-- An ambient inverse for any genuine regular chart, on a common
neighborhood of full smoothness. No full-dimensional chart assumption. -/
theorem smooth_inverse_near_regular {k d : ℕ} {O : Set (E k)} {F : E k → E d}
    (h : Area.Regular O F) {x:E k}(hx:x∈O) :
    ∃ Y : E d → E k, (∀ᶠ y in 𝓝 (F x), Y y ∈ O ∧ ContDiffAt ℝ ∞ Y y) ∧
      ∀ᶠ z in 𝓝 x, Y (F z) = z := by
  obtain ⟨S, hS⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (h.2.2.1 x hx)
  let g := S ∘ F
  have hgs : ContDiffOn ℝ ∞ g O := S.contDiff.comp_contDiffOn h.2.1
  have hg := hgs.contDiffAt (h.1.mem_nhds hx)
  have hX := h.2.1.contDiffAt (h.1.mem_nhds hx)
  have hId : S.comp (fderiv ℝ F x) = ContinuousLinearMap.id ℝ (E k) :=
    ContinuousLinearMap.ext hS
  have hD : HasFDerivAt g (ContinuousLinearEquiv.refl ℝ (E k)).toContinuousLinearMap x := by
    change HasFDerivAt g (ContinuousLinearMap.id ℝ (E k)) x
    rw [← hId]
    exact S.comp_hasFDerivAt (hX.differentiableAt (by simp)).hasFDerivAt
  let e := hg.toOpenPartialHomeomorph g hD (by simp)
  have hx' : x ∈ e.source := hg.mem_toOpenPartialHomeomorph_source hD (by simp)
  have hi : Injective (fderiv ℝ g x) := by
    rw [hD.fderiv]
    exact fun _ _ h => h
  have hfd : ContinuousAt (fderiv ℝ g) x :=
    (hgs.continuousOn_fderiv_of_isOpen h.1 (by simp)).continuousAt (h.1.mem_nhds hx)
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ O ∧ Injective (fderiv ℝ g z) :=
    (eventually_mem_set.mpr (h.1.mem_nhds hx)).and
      (hfd.eventually_mem (ContinuousLinearMap.isOpen_injective.mem_nhds hi))
  have htarget : ∀ᶠ w in 𝓝 (S (F x)), e.symm w ∈ O ∧ ContDiffAt ℝ ∞ e.symm w := by
    change ∀ᶠ w in 𝓝 (e x), _
    filter_upwards [e.open_target.mem_nhds (e.map_source hx'), (e.tendsto_symm hx').eventually hnear]
      with w hw hxw
    refine ⟨hxw.1, Geometry.contDiffAt_of_regular_comp
      (hgs.contDiffAt (h.1.mem_nhds hxw.1)) hxw.2 (e.continuousAt_symm hw).tendsto rfl ?_⟩
    exact contDiffAt_id.congr_of_eventuallyEq (e.eventually_right_inverse hw)
  refine ⟨e.symm ∘ S, ?_, e.eventually_left_inverse hx'⟩
  filter_upwards [S.continuous.continuousAt.tendsto.eventually htarget] with y hy
  exact ⟨hy.1, hy.2.comp y S.contDiff.contDiffAt⟩

end YauGap.Limit
