module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Sections of coverings over two overlapping Euclidean chart domains -/

@[expose] public noncomputable section

open Set Filter Topology

namespace YauGap.Separation

variable {B T A : Type*} [TopologicalSpace B] [TopologicalSpace T] [TopologicalSpace A]
    {p : T → B}

/-- A local section over a chart with simply connected, locally path connected model
and full target. The prescribed point fixes the choice of lift. -/
theorem section_on_source [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (hp : IsCoveringMap p) (e : OpenPartialHomeomorph B A) (ht : e.target = univ)
    {x : B} (hx : x ∈ e.source) {z : T} (hz : p z = x) :
    ∃ f : B → T, ContinuousOn f e.source ∧ (∀ y ∈ e.source, p (f y) = y) ∧ f x = z := by
  have hc : Continuous e.symm := continuousOn_univ.mp (ht ▸ e.continuousOn_symm)
  let u : C(A, B) := ⟨e.symm, hc⟩
  obtain ⟨F, ⟨hF, hf⟩, _⟩ := hp.existsUnique_continuousMap_lifts u (e x) z
    (hz.trans (e.left_inv hx).symm)
  exact ⟨F ∘ e, F.continuous.comp_continuousOn e.continuousOn,
    fun y hy => (congrFun hf (e y)).trans (e.left_inv hy), hF⟩

theorem section_of_two_charts [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (hp : IsCoveringMap p) (honto : Function.Surjective p)
    (e g : OpenPartialHomeomorph B A) (he : e.target = univ) (hg : g.target = univ)
    (hc : e.source ∪ g.source = univ) (hconn : IsConnected (e.source ∩ g.source)) :
    ∃ f : B → T, Continuous f ∧ ∀ y, p (f y) = y := by
  classical
  obtain ⟨x, hx⟩ := hconn.nonempty
  obtain ⟨z, hz⟩ := honto x
  obtain ⟨u, hu, hlu, hux⟩ := section_on_source hp e he hx.1 hz
  obtain ⟨v, hv, hlv, hvx⟩ := section_on_source hp g hg hx.2 hz
  have huv : EqOn u v (e.source ∩ g.source) :=
    hp.eqOn_of_comp_eqOn hconn.isPreconnected (hu.mono inter_subset_left)
      (hv.mono inter_subset_right) (fun y hy => (hlu y hy.1).trans (hlv y hy.2).symm)
      hx (hux.trans hvx.symm)
  let f := e.source.piecewise u v
  have ha : EqOn f u e.source := fun y hy => piecewise_eq_of_mem _ _ _ hy
  have hb : EqOn f v g.source := by
    intro y hy
    by_cases hy' : y ∈ e.source
    · exact (ha hy').trans (huv ⟨hy', hy⟩)
    · exact piecewise_eq_of_notMem _ _ _ hy'
  refine ⟨f, continuousOn_univ.mp ?_, fun y => ?_⟩
  · rw [← hc]
    exact (hu.congr ha).union_of_isOpen (hv.congr hb) e.open_source g.open_source
  · have hy : y ∈ e.source ∪ g.source := hc.symm ▸ mem_univ y
    rcases hy with h | h
    · rw [ha h]; exact hlu y h
    · rw [hb h]; exact hlv y h

end YauGap.Separation
