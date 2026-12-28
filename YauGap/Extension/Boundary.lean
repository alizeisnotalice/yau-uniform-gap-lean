module

public import YauGap.Extension.WeakChart
public import YauGap.Regularity.Orbit

/-! # The translated zero-boundary part stays in the space of variations -/

@[expose] public noncomputable section

open MeasureTheory Filter Function Set
open scoped ContDiff Topology

namespace YauGap.Extension

open Regularity

variable {n : ℕ} {M O : Set (E (n+2))} {U K L : Set (E n)} {X : E n → E (n+2)}
  {f : E (n+2) → ℝ} {hM : Hypersurface M} {η : E n → ℝ} {h : E n}

/-- The open part of a compact parameter region lying on the chosen side.
The support of a moving chart will be contained in the larger interior. -/
def ParamSide (K L : Set (E n)) (X : E n → E (n+2)) (O : Set (E (n+2))) : Prop :=
  ∀ x ∈ interior L, X x ∈ O ↔ x ∈ interior K

theorem ParamSide.image_subset (hD : ParamSide K L X O) (hkl : K ⊆ L) :
    X '' interior K ⊆ O := by
  rintro _ ⟨x, hx, rfl⟩
  exact (hD x (interior_mono hkl hx)).mpr hx

theorem ParamSide.shifted (hD : ParamSide K L X O)
    (hl : MapsTo (shift η h) (interior L) (interior L))
    (hk : ∀ x ∈ interior L, shift η h x ∈ interior K ↔ x ∈ interior K) :
    ParamSide K L (X ∘ shift η h) O :=
  fun x hx => (hD _ (hl hx)).trans (hk x hx)

theorem vanishes_near (hX : Patch M U X) (hL : L ⊆ U)
    (hD : ParamSide K L X O) (hs : tsupport f ∩ M ⊆ O)
    {x : E n} (hx : x ∈ interior L) (hxo : x ∉ interior K) :
    (f ∘ X) =ᶠ[𝓝 x] 0 := by
  have hxU := hL (interior_subset hx)
  have hm := Area.patch_image_subset hX Subset.rfl (mem_image_of_mem X hxU)
  have ht : X x ∉ tsupport f := fun ht => hxo ((hD x hx).mp (hs ⟨ht, hm⟩))
  exact (notMem_tsupport_iff_eventuallyEq.mp ht).comp_tendsto
    (hX.2.1.continuousOn.continuousAt (hX.1.mem_nhds hxU))

theorem shift_sub_support_side (hX : Patch M U X) (hY : Patch M U (X ∘ shift η h))
    (hL : L ⊆ U) (hD : ParamSide K L X O) (hD' : ParamSide K L (X ∘ shift η h) O)
    (hs : tsupport f ∩ M ⊆ O) (hη : tsupport η ⊆ interior L) :
    tsupport (fun x => f (X (shift η h x)) - f (X x)) ⊆ interior K := by
  intro x hx
  have hxL := hη (shift_sub_support (η := η) (f ∘ X) h hx)
  by_contra ho
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  filter_upwards [vanishes_near hX hL hD hs hxL ho, vanishes_near hY hL hD' hs hxL ho]
    with y hy hy'
  exact sub_eq_zero.mpr (hy'.trans hy.symm)

namespace WeakDirichlet

variable (w : WeakDirichlet hM O f) [CompactSpace K]

theorem shifted_affine (hX : Patch M U X) (hY : Patch M U (X ∘ shift η h))
    (hk : K ⊆ L) (hL : L ⊆ U) (hD : ParamSide K L X O) (hD' : ParamSide K L (X ∘ shift η h) O)
    (hη : tsupport η ⊆ interior L) {p q : JetSpace K}
    (hp : Tendsto (fun j => jetL2 K (w.seq j ∘ X)) atTop (𝓝 p))
    (hq : Tendsto (fun j => jetL2 K (w.seq j ∘ (X ∘ shift η h))) atTop (𝓝 q)) :
    ∃ z : variations K,
      q = p - jetL2 K (f ∘ X) + jetL2 K (f ∘ (X ∘ shift η h)) + z.val := by
  let g (j : ℕ) (x : E (n+2)) := w.seq j x - f x
  have hg (j : ℕ) : ContDiff ℝ ∞ (g j) := (w.smooth j).sub w.lift_smooth
  have sub_limit {Y : E n → E (n+2)} {r : JetSpace K}
      (h : Patch M U Y) (hr : Tendsto (fun j => jetL2 K (w.seq j ∘ Y)) atTop (𝓝 r)) :
      Tendsto (fun j => jetL2 K (g j ∘ Y)) atTop (𝓝 (r - jetL2 K (f ∘ Y))) := by
    apply (hr.sub (tendsto_const_nhds (x := jetL2 K (f ∘ Y)))).congr
    exact fun j => (jetL2_sub (smooth_comp_chart h (hk.trans hL) (w.smooth j))
      (smooth_comp_chart h (hk.trans hL) w.lift_smooth)).symm
  obtain ⟨z, hz⟩ := affine_of_smooth_approximation (sub_limit hX hp) (sub_limit hY hq)
    (fun j => smooth_comp_chart hX (hk.trans hL) (hg j))
    (fun j => smooth_comp_chart hY (hk.trans hL) (hg j))
    (fun j => shift_sub_smooth (f := g j ∘ X) (h := h) hη
      (smooth_comp_chart hX hL (hg j)) (smooth_comp_chart hY hL (hg j)))
    (fun j => shift_sub_support_side hX hY hL hD hD' (w.support j) hη)
  refine ⟨z, ?_⟩
  rw [sub_eq_iff_eq_add.mp hz]
  abel

end WeakDirichlet

end YauGap.Extension
