module

public import YauGap.Limit.SupportedHelmholtzChart
public import YauGap.Extension.Boundary
public import YauGap.Regularity.Orbit

/-! # The translated zero-boundary part stays in the space of variations -/

@[expose] public noncomputable section

open MeasureTheory Filter Function Set
open scoped ContDiff Topology

namespace YauGap.Limit

open Regularity YauGap.Extension

variable {n : ℕ} {M O : Set (E (n+2))} {U K L : Set (E n)} {X : E n → E (n+2)}
  {f : E (n+2) → ℝ} {hM : Hypersurface M} {η : E n → ℝ} {h : E n}

namespace WeakHelmholtzDirichlet

variable {lam:ℝ} (w : WeakHelmholtzDirichlet lam hM O f) [CompactSpace K]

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

end WeakHelmholtzDirichlet

end YauGap.Limit
