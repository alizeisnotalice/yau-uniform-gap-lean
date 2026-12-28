module

public import YauGap.Harmonic.SideLift
public import YauGap.Separation.Regions

/-! # Variational harmonic extensions on the actual two complementary domains -/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Extension

open Separation Harmonic

variable {n : ℕ} {M : Set (E (n+2))} {c : Round n → Bool}

theorem round_eq (n : ℕ) : Round n = unitSphere n := by
  ext x
  simp [Round, unitSphere]

theorem region_rel_open (hc : GlobalSides (wall M) c) (hM : Hypersurface M) (b : Bool) :
    ∃ O, IsOpen O ∧ region M c b = unitSphere n ∩ O := by
  rw [← round_eq]
  exact hc.region_open hM b

theorem region_coercive (hc : GlobalSides (wall M) c) (hM : Hypersurface M) (b : Bool) :
    IsCoercive (variationForm (sideGradientL2 (region M c b)) (sideVariations (region M c b))) := by
  obtain ⟨O, ho, he⟩ := region_rel_open hc hM (!b)
  refine side_variations_coercive (hc.region_measurable hM b) ho ?_ ?_
  · rw [← he]
    exact (hc.region_connected hM _).nonempty
  · rw [← he]
    cases b
    · exact (region_disjoint M c).symm
    · exact region_disjoint M c

theorem region_boundary_disjoint (M : Set (E (n+2))) (c : Round n → Bool) (b : Bool) :
    Disjoint M (region M c b) :=
  disjoint_left.mpr fun _ hx hy => (region_subset M c b hy).2 hx

/-- The two extended jets are obtained from the same smooth function.
The affine-space condition is witnessed by approximants that agree with
that function pointwise on the entire interface. -/
def DirichletSolution (M D : Set (E (n+2))) (f : E (n+2) → ℝ)
    (hf : ContDiff ℝ ∞ f) (p : SideJetSpace D) : Prop :=
  p - sideJetL2 D f hf ∈ sideVariations D ∧
  (∃ s : ℕ → E (n+2) → ℝ, ∃ hs : ∀ j, ContDiff ℝ ∞ (s j),
    (∀ j, EqOn (s j) f M) ∧ Tendsto (fun j => sideJetL2 D (s j) (hs j)) atTop (𝓝 p)) ∧
  (∀ g : E (n+2) → ℝ, ContDiff ℝ ∞ g → sideSupported D g →
    (∫ x, ⟪sideGradientL2 D p x, Geometry.roundGradient g x⟫_ℝ ∂sideMeasure D) = 0) ∧
  ∀ q : SideJetSpace D, q - sideJetL2 D f hf ∈ sideVariations D →
    ‖sideGradientL2 D p‖ ^ 2 ≤ ‖sideGradientL2 D q‖ ^ 2

theorem region_dirichlet (hc : GlobalSides (wall M) c) (hM : Hypersurface M) (b : Bool)
    (f : E (n+2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃! p : SideJetSpace (region M c b), DirichletSolution M (region M c b) f hf p := by
  have hC := region_coercive hc hM b
  have hm : M ⊆ unitSphere n := fun _ hx => hM.2.2.1 _ hx
  have ht := harmonicSideJet_same_trace (D := region M c b) f hf
  exact ⟨harmonicSideJet (region M c b) f hf,
    ⟨ht, exists_smooth_approximants_of_same_trace hm (region_boundary_disjoint M c b) f hf ht,
      fun _ hg hs => harmonicSideJet_weak hC f hf hg hs,
      fun _ hq => harmonicSideJet_minimal hC f hf hq⟩,
    fun _ hq => harmonicSideJet_unique hC f hf hq.1 (hq.2.2.2 _ ht)⟩

/-- The fixed open domains work for all smooth boundary values. -/
theorem two_sided_weak_extension (hM : Hypersurface M) (hn : 0 < n) :
    ∃ A B : Set (E (n+2)), IsConnected A ∧ IsConnected B ∧ Disjoint A B ∧
      A ∪ B = unitSphere n \ M ∧ closure A = A ∪ M ∧ closure B = B ∪ M ∧
      (∃ O, IsOpen O ∧ A = unitSphere n ∩ O) ∧ (∃ O, IsOpen O ∧ B = unitSphere n ∩ O) ∧
      ∀ f : E (n+2) → ℝ, ∀ hf : ContDiff ℝ ∞ f,
        (∃! p : SideJetSpace A, DirichletSolution M A f hf p) ∧
        (∃! p : SideJetSpace B, DirichletSolution M B f hf p) := by
  obtain ⟨c, hc⟩ := exists_global_sides hM hn
  have hu := region_union M c
  rw [round_eq] at hu
  exact ⟨_, _, hc.region_connected hM false, hc.region_connected hM true, region_disjoint M c,
    hu, hc.region_closure hM false, hc.region_closure hM true,
    region_rel_open hc hM false, region_rel_open hc hM true,
    fun f hf => ⟨region_dirichlet hc hM false f hf, region_dirichlet hc hM true f hf⟩⟩

end YauGap.Extension
