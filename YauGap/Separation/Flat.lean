module

public import YauGap.Separation.Local
public import YauGap.Definitions
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # The two local sides supplied by a flattened boundary chart -/

@[expose] public noncomputable section

open Set Filter Topology Metric

namespace YauGap.Separation

variable {n : ℕ} {B : Type*} [TopologicalSpace B] {D : Set B}

def signBit (t : ℝ) : Bool := decide (0 < t)

def halfInterval (r : ℝ) (b : Bool) : Set ℝ :=
  if b then Ioo 0 r else Ioo (-r) 0

theorem halfInterval_iff (r t : ℝ) (b : Bool) :
    t ∈ halfInterval r b ↔ t ∈ ball (0 : ℝ) r ∧ t ≠ 0 ∧ signBit t = b := by
  cases b <;> simp [halfInterval, signBit, abs_lt] <;>
    constructor <;> intro h <;> rcases h with ⟨ha, hb⟩ <;> first
    | exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    | obtain ⟨h₁, h₂⟩ := ha; obtain ⟨h₃, h₄⟩ := hb; constructor <;> grind

theorem zero_mem_closure_halfInterval {r : ℝ} (hr : 0 < r) (b : Bool) :
    (0 : ℝ) ∈ closure (halfInterval r b) := by
  cases b
  · change (0 : ℝ) ∈ closure (Ioo (-r) 0)
    rw [closure_Ioo (neg_lt_zero.mpr hr).ne]
    exact ⟨(neg_lt_zero.mpr hr).le, le_rfl⟩
  · change (0 : ℝ) ∈ closure (Ioo 0 r)
    rw [closure_Ioo hr.ne]
    exact ⟨le_rfl, hr.le⟩

theorem continuousAt_signBit {t : ℝ} (ht : t ≠ 0) : ContinuousAt signBit t := by
  rw [ContinuousAt, nhds_discrete Bool, tendsto_pure]
  rcases lt_or_gt_of_ne ht with h | h
  · filter_upwards [gt_mem_nhds h] with y hy
    simp [signBit, not_lt_of_ge h.le, not_lt_of_ge (le_of_lt hy)]
  · filter_upwards [lt_mem_nhds h] with y hy
    simp [signBit, h, (show 0 < y from hy)]

variable (e : OpenPartialHomeomorph B (E n × ℝ))
    (he : ∀ x ∈ e.source, x ∈ D ↔ (e x).2 = 0)

def flatLabel (x : B) := signBit (e x).2

theorem ball_at_zero {x : B} (hx : (e x).2 = 0) (r : ℝ) :
    ball (e x) r = ball (e x).1 r ×ˢ ball (0 : ℝ) r := by
  rw [ball_prod_same, ← hx]

include he in
theorem part_flat {x : B} (hx : x ∈ e.source) (hxD : x ∈ D)
    {r : ℝ} (hr : ball (e x) r ⊆ e.target) (b : Bool) :
    part D (e.source ∩ e ⁻¹' ball (e x) r) (flatLabel e) b =
      e.symm '' (ball (e x).1 r ×ˢ halfInterval r b) := by
  have heq := ball_at_zero e ((he x hx).mp hxD) r
  ext y
  constructor
  · rintro ⟨⟨hy, hm⟩, hyD, hb⟩
    change e y ∈ ball (e x) r at hm
    rw [heq] at hm
    exact ⟨e y, ⟨hm.1, (halfInterval_iff _ _ _).mpr
      ⟨hm.2, (he y hy).not.mp hyD, hb⟩⟩, e.left_inv hy⟩
  · rintro ⟨z, ⟨hz₁, hz₂⟩, rfl⟩
    obtain ⟨hz, hne, hb⟩ := (halfInterval_iff _ _ _).mp hz₂
    have hm : z ∈ ball (e x) r := by rw [heq]; exact ⟨hz₁, hz⟩
    have ht := hr hm
    have hs := e.map_target ht
    refine ⟨⟨hs, ?_⟩, (he _ hs).not.mpr ?_, ?_⟩
    · rw [mem_preimage, e.right_inv ht]; exact hm
    · rw [e.right_inv ht]; exact hne
    · rw [flatLabel, e.right_inv ht]; exact hb

include he in
theorem splitsAt_flat {x : B} (hx : x ∈ e.source) (hxD : x ∈ D) :
    SplitsAt D (flatLabel e) x := by
  intro V hV
  have ht := e.map_source hx
  have hv : e.symm ⁻¹' V ∈ 𝓝 (e x) := (e.symm.continuousAt ht).preimage_mem_nhds
    (by rw [e.left_inv hx]; exact hV)
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds ht) hv)
  have hrt : ball (e x) r ⊆ e.target := h.trans inter_subset_left
  refine ⟨e.source ∩ e ⁻¹' ball (e x) r, inter_mem (e.open_source.mem_nhds hx)
    ((e.continuousAt hx).preimage_mem_nhds (ball_mem_nhds _ hr)), ?_, ?_⟩
  · rintro y ⟨hy, hm⟩
    have h' : e.symm (e y) ∈ V := (h hm).2
    rwa [e.left_inv hy] at h'
  intro b
  rw [part_flat e he hx hxD hrt]
  have ht' : ball (e x).1 r ×ˢ halfInterval r b ⊆ e.target := by
    intro z hz
    apply hrt
    rw [ball_at_zero e ((he x hx).mp hxD)]
    exact ⟨hz.1, ((halfInterval_iff _ _ _).mp hz.2).1⟩
  have hp : IsPreconnected (halfInterval r b) := by cases b <;> exact isPreconnected_Ioo
  refine ⟨(isPreconnected_ball.prod hp).image _ (e.continuousOn_symm.mono ht'), ?_⟩
  have hc : e x ∈ closure (ball (e x).1 r ×ˢ halfInterval r b) := by
    rw [closure_prod_eq]
    exact ⟨subset_closure (mem_ball_self hr), by
      rw [(he x hx).mp hxD]; exact zero_mem_closure_halfInterval hr b⟩
  simpa only [e.left_inv hx] using mem_closure_image (e.symm.continuousAt ht) hc

def flatChart (he : ∀ x ∈ e.source, x ∈ D ↔ (e x).2 = 0) : SideChart D where
  base := e.source
  isOpen := e.open_source
  label := flatLabel e
  cont := fun x hx => ((continuousAt_signBit ((he x hx.1).not.mp hx.2)).comp (f := fun y => (e y).2)
    (e.continuousAt hx.1).snd).continuousWithinAt
  splits := fun _ hx hxD => splitsAt_flat e he hx hxD

end YauGap.Separation
