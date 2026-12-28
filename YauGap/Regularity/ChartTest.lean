module

public import YauGap.Green.Extension
public import YauGap.Green.Gradient

@[expose] public noncomputable section

open scoped ContDiff Topology
open Filter Function Metric Set

namespace YauGap.Regularity

variable {n : ℕ} {M : Set (E (n + 2))} {U K : Set (E n)} {X : E n → E (n + 2)}

private theorem smoothAlong_of_local_ambient {f : E (n + 2) → ℝ}
    (hf : ∀ x ∈ M, ∃ O : Set (E (n + 2)), IsOpen O ∧ x ∈ O ∧
      ∃ F : E (n + 2) → ℝ, ContDiffOn ℝ ∞ F O ∧ EqOn F f (M ∩ O)) :
    Green.SmoothAlong M f := by
  intro V Y h y hy
  have hm {z : E n} (hz : z ∈ V) : Y z ∈ M :=
    Area.patch_image_subset h Subset.rfl ⟨z, hz, rfl⟩
  obtain ⟨O, hO, hyO, F, hF, hEq⟩ := hf (Y y) (hm hy)
  have hY := h.2.1.contDiffAt (h.1.mem_nhds hy)
  have hcomp : (f ∘ Y) =ᶠ[𝓝 y] F ∘ Y := by
    filter_upwards [h.1.mem_nhds hy, hY.continuousAt.tendsto.eventually (hO.mem_nhds hyO)]
      with z hz hzO
    exact (hEq ⟨hm hz, hzO⟩).symm
  exact (((hF.contDiffAt (hO.mem_nhds hyO)).comp y hY).congr_of_eventuallyEq hcomp).contDiffWithinAt

private theorem surfaceGradient_eq_zero_off_closed (hM : Hypersurface M)
    {S : Set (E (n + 2))} (hS : IsClosed S) {g : E (n + 2) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hzero : ∀ x ∈ M, x ∉ S → g x = 0) {x : E (n + 2)} (hx : x ∈ M) (hxS : x ∉ S) :
    surfaceGradient M g x = 0 := by
  obtain ⟨V, Y, h, y, hy, rfl⟩ := hM.2.2.2.1 x hx
  have hY := h.2.1.continuousOn.continuousAt (h.1.mem_nhds hy)
  have heq : (g ∘ Y) =ᶠ[𝓝 y] (fun _ => 0) := by
    filter_upwards [h.1.mem_nhds hy,
      hY.tendsto.eventually (hS.isOpen_compl.mem_nhds hxS)] with z hz hzs
    exact hzero (Y z) (Area.patch_image_subset h Subset.rfl ⟨z, hz, rfl⟩) hzs
  have hd : fderiv ℝ (g ∘ Y) y = 0 := by rw [heq.fderiv_eq, fderiv_const_apply]
  have hg' : DifferentiableAt ℝ g (Y y) := hg.contDiffAt.differentiableAt (by simp)
  rw [← Green.push_gradCoeffs h hy hg', Green.gradCoeffs, hd]
  simp [Matrix.mulVec, dotProduct]

/-- A smooth test supported in the interior of a compact chart region extends to a smooth
ambient test. On the surface, both its value and its tangential gradient vanish off the chart
image of that compact region. -/
theorem exists_chart_test (hM : Hypersurface M) (h : Patch M U X)
    (hc : IsCompact K) (hk : K ⊆ U) (φ : E n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφK : tsupport φ ⊆ interior K) :
    ∃ g : E (n + 2) → ℝ, ContDiff ℝ ∞ g ∧ EqOn (g ∘ X) φ U ∧
      ∀ x ∈ M, x ∉ X '' K → g x = 0 ∧ surfaceGradient M g x = 0 := by
  let q : U → E (n + 2) := U.domRestrict X
  let f := Function.extend q (fun y : U => φ y.val) 0
  have hq : Injective q := h.2.2.2.1.injective
  have hfin : EqOn (f ∘ X) φ U := fun y hy =>
    hq.extend_apply (fun z : U => φ z.val) (fun _ => 0) ⟨y, hy⟩
  have hfout : ∀ x ∉ X '' K, f x = 0 := by
    intro x hx
    by_cases hxU : x ∈ X '' U
    · obtain ⟨y, hy, rfl⟩ := hxU
      exact (hfin hy).trans (image_eq_zero_of_notMem_tsupport
        (fun hs => hx ⟨y, interior_subset (hφK hs), rfl⟩))
    · exact Function.extend_apply' (f := q) (fun y : U => φ y.val) (fun _ => 0) x
        (fun ⟨y, hy⟩ => hxU ⟨y.val, y.property, hy⟩)
  have hclosed : IsClosed (X '' K) := (hc.image_of_continuousOn (h.2.1.continuousOn.mono hk)).isClosed
  have hlocal : ∀ x ∈ M, ∃ O : Set (E (n + 2)), IsOpen O ∧ x ∈ O ∧
      ∃ F : E (n + 2) → ℝ, ContDiffOn ℝ ∞ F O ∧ EqOn F f (M ∩ O) := by
    intro x _
    by_cases hx : x ∈ X '' K
    · obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨Y, hY, hleft⟩ := Green.smooth_inverse_near h (hk hy)
      obtain ⟨T, hT, hTo, hTy⟩ := _root_.mem_nhds_iff.mp hY
      obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp
        (show {z | z ∈ U ∧ Y (X z) = z} ∈ 𝓝 y from inter_mem (h.1.mem_nhds (hk hy)) hleft)
      obtain ⟨W, hW, hyW, hImg⟩ := exists_open_of_patch_ball h hr (fun _ hz => (hB hz).1)
      refine ⟨T ∩ W, hTo.inter hW, ⟨hTy, hyW⟩, φ ∘ Y, ?_, ?_⟩
      · exact fun z hz => (hφ.contDiffAt.comp z (hT hz.1).2).contDiffWithinAt
      · rintro z ⟨hzM, _, hzW⟩
        obtain ⟨w, hw, rfl⟩ := hImg.symm.subset ⟨hzM, hzW⟩
        exact (congrArg φ (hB hw).2).trans (hfin (hB hw).1).symm
    · exact ⟨(X '' K)ᶜ, hclosed.isOpen_compl, hx, fun _ => 0, contDiffOn_const,
        fun x hz => (hfout x hz.2).symm⟩
  obtain ⟨g, hg, hgf⟩ := Green.exists_extension hM (smoothAlong_of_local_ambient hlocal)
  have hgout : ∀ x ∈ M, x ∉ X '' K → g x = 0 := fun x hx hxK => (hgf hx).trans (hfout x hxK)
  refine ⟨g, hg, ?_, fun x hx hxK => ⟨hgout x hx hxK,
    surfaceGradient_eq_zero_off_closed hM hclosed hg hgout hx hxK⟩⟩
  exact fun y hy => (hgf (Area.patch_image_subset h Subset.rfl ⟨y, hy, rfl⟩)).trans (hfin hy)

end YauGap.Regularity
