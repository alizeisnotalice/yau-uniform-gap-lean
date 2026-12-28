module

public import YauGap.Separation.Covering
public import YauGap.Definitions
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Normed.Module.Connected

/-! # Every surjective covering of the round sphere in dimension at least two
admits a section. -/

@[expose] public noncomputable section

open Set Filter Topology Metric Module

namespace YauGap.Separation

variable {B : Type*} [TopologicalSpace B] {n : ℕ}

/-- The intersection of two distinct punctured-sphere charts is connected. -/
theorem punctured_chart_connected (hn : 1 < n) (e : OpenPartialHomeomorph B (E n))
    (ht : e.target = univ) {q : B} (hq : q ∈ e.source) :
    IsConnected (e.source ∩ {q}ᶜ) := by
  have hdim : 1 < Module.rank ℝ (E n) :=
    one_lt_rank_of_one_lt_finrank (by simpa [E] using hn)
  have hc := isConnected_compl_singleton_of_one_lt_rank hdim (e q)
  have he : e.symm '' ({e q}ᶜ : Set (E n)) = e.source ∩ {q}ᶜ := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : z ∈ e.target := by rw [ht]; exact mem_univ z
      exact ⟨e.map_target hz', fun h => hz ((e.right_inv hz').symm.trans (congrArg e h))⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨e x, fun h => hx' (e.injOn hx hq h), e.left_inv hx⟩
  rw [← he]
  exact hc.image _ (e.continuousOn_symm.mono (by rw [ht]; exact subset_univ _))

abbrev Round (n : ℕ) := sphere (0 : E (n+2)) 1

theorem sphere_has_section (hn : 0 < n) (q : Round n)
    {T : Type*} [TopologicalSpace T] {p : T → Round n}
    (hp : IsCoveringMap p) (ho : Function.Surjective p) :
    ∃ f : Round n → T, Continuous f ∧ ∀ y, p (f y) = y := by
  have : Fact (finrank ℝ (E (n+2)) = (n+1) + 1) := ⟨by simp [E]⟩
  have hne : q ≠ -q := ne_neg_of_mem_unit_sphere ℝ q
  refine section_of_two_charts hp ho (stereographic' (n+1) q) (stereographic' (n+1) (-q))
    (stereographic'_target _) (stereographic'_target _) ?_ ?_
  · rw [stereographic'_source, stereographic'_source]
    exact eq_univ_of_forall fun x => or_iff_not_imp_left.mpr fun hx =>
      (show x ≠ -q by rw [show x = q from not_not.mp hx]; exact hne)
  · rw [stereographic'_source (-q)]
    exact punctured_chart_connected (by omega) _ (stereographic'_target _)
      (by rw [stereographic'_source]; exact hne.symm)

end YauGap.Separation
