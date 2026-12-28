module

public import YauGap.Separation.Inverse
public import YauGap.Separation.Sphere
public import YauGap.Geometry.ReillyPatchCollar

/-! # From the normal strip to a spherical boundary chart -/

@[expose] public noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

namespace YauGap.Separation

open Geometry

variable {n : ℕ} {M : Set (E (n+2))}

def wall (M : Set (E (n+2))) : Set (Round n) :=
  Subtype.val ⁻¹' M

def roundMap (q : Round n) (y : E (n+2)) : Round n := by
  classical
  exact if h : y ∈ Round n then ⟨y, h⟩ else q

theorem coe_roundMap (q : Round n) {y : E (n+2)} (hy : ‖y‖ = 1) :
    (roundMap q y).val = y := by
  have h : y ∈ Round n := by simp [Round, hy]
  rw [roundMap, dite_eq_left h]

theorem exists_flattening (hM : Hypersurface M) {q : Round n} (hq : q ∈ wall M) :
    ∃ e : OpenPartialHomeomorph (Round n) (E n × ℝ), q ∈ e.source ∧
      ∀ t ∈ e.source, t ∈ wall M ↔ (e t).2 = 0 := by
  obtain ⟨U, X, h, x, hx, hq'⟩ := hM.2.2.2.1 q.val hq
  obtain ⟨ν, Y, _, hy, _, hleft, hright, hreg, _⟩ :=
    exists_patch_sphericalNormalStrip_coordinates h hx hM.2.2.1
  let P := sphericalNormalStrip X ν
  let F := roundMap q ∘ P
  let G (z : Round n) := Y z.val
  have hp : P (x, 0) = q.val := (sphericalNormalStrip_zero X ν x).trans hq'
  have hqnorm : ‖q.val‖ = 1 := hM.2.2.1 _ hq
  have hFq : F (x, 0) = q := Subtype.ext (by rw [show F (x, 0) = roundMap q (P (x,0)) from rfl,
    hp, coe_roundMap _ hqnorm])
  have he : ∀ᶠ z in 𝓝 (x, (0 : ℝ)), (F z).val = P z :=
    hleft.mono fun z hz => coe_roundMap _ hz.2.1
  have hF : ∀ᶠ z in 𝓝 (x, (0 : ℝ)),
      ContinuousAt F z ∧ G (F z) = z ∧ (F z ∈ wall M ↔ z.2 = 0) := by
    filter_upwards [he.eventually_nhds, hleft, hreg] with z hz hzl hzr
    refine ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      (hzr.1.continuousAt.congr_of_eventuallyEq hz), ?_, ?_⟩
    · change Y (F z).val = z
      rw [hz.self_of_nhds]
      exact hzl.1
    · change (F z).val ∈ M ↔ z.2 = 0
      rw [hz.self_of_nhds]
      exact hzl.2.2
  rw [hq'] at hright hy
  have hY := (show ContDiffAt ℝ 1 Y q.val from hy.of_le (by simp)).eventually (by simp)
  have hG : ∀ᶠ t in 𝓝 q, ContinuousAt G t ∧ F (G t) = t := by
    have hv : Tendsto (Subtype.val : Round n → E (n+2)) (𝓝 q) (𝓝 q.val) :=
      continuous_subtypeVal.tendsto q
    filter_upwards [hv.eventually hY, hv.eventually hright] with z hz hzr
    refine ⟨hz.continuousAt.comp continuousAt_subtypeVal, Subtype.ext ?_⟩
    have hz' : ‖z.val‖ = 1 := norm_eq_of_mem_sphere z
    change (roundMap q (sphericalNormalStrip X ν (Y z.val))).val = z.val
    rw [(hzr hz').1, coe_roundMap _ hz']
  obtain ⟨e, heq, _, hmem, _⟩ := chart_of_germs (D := wall M)
    (R := {z : E n × ℝ | z.2 = 0}) F G hFq hF hG
  exact ⟨e, heq, hmem⟩

end YauGap.Separation
