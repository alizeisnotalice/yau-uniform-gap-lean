module

public import YauGap.Green.Localization
public import YauGap.Green.Inverse

/-! # Extending intrinsic smooth functions to ambient representatives -/

@[expose] public noncomputable section

namespace YauGap.Green

open Filter Set
open scoped Topology ContDiff

variable {n : ℕ} {M : Set (E (n+2))}

/-- Smoothness tested only in the regular charts of the hypersurface. -/
def SmoothAlong (M : Set (E (n+2))) (f : E (n+2) → ℝ) : Prop :=
  ∀ U X, Patch M U X → ContDiffOn ℝ ∞ (f ∘ X) U

theorem smoothAlong_of_contDiff (M : Set (E (n+2))) {f : E (n+2) → ℝ}
    (hf : ContDiff ℝ ∞ f) : SmoothAlong M f :=
  fun _ _ h => hf.comp_contDiffOn h.2.1

/-- Every intrinsically smooth function on the compact hypersurface admits a
smooth extension to the Euclidean ambient space. No extension is assumed in
the definition of the positive spectrum. -/
theorem exists_extension (hM : Hypersurface M) {f : E (n+2) → ℝ} (hf : SmoothAlong M f) :
    ∃ F : E (n+2) → ℝ, ContDiff ℝ ∞ F ∧ EqOn F f M := by
  let P := fun g : E (n+2) → ℝ => ∃ F : E (n+2) → ℝ,
    ContDiff ℝ ∞ F ∧ EqOn F (fun y => g y * f y) M
  suffices P (fun _ => 1) by simpa only [P, one_mul] using this
  refine localize_test hM.1 P ?_ ?_ ?_ _ contDiff_const
  · intro g _ hd
    refine ⟨fun _ => 0, contDiff_const, ?_⟩
    intro y hy
    have hz : g y = 0 := image_eq_zero_of_notMem_tsupport (Set.disjoint_left.mp hd hy)
    exact (congrArg (fun t => t * f y) hz).trans (zero_mul _ ) |>.symm
  · rintro g h _ _ ⟨F, hs, hF⟩ ⟨G, ht, hG⟩
    refine ⟨fun y => F y + G y, hs.add ht, ?_⟩
    intro y hy
    exact (congrArg₂ (· + ·) (hF hy) (hG hy)).trans (add_mul _ _ _).symm
  · intro x hx
    obtain ⟨U, X, h, u, hu, rfl⟩ := hM.2.2.2.1 x hx
    obtain ⟨O, ho, hxu, F, hF, heq⟩ := exists_local_representative h hu (hf U X h)
    refine ⟨O, ho, hxu, fun g hg hs => ⟨fun y => g y * F y, ?_, ?_⟩⟩
    · exact contDiff_mul_of_tsupport hg (fun _ hy => hF.contDiffAt (ho.mem_nhds (hs hy)))
    · intro y hy
      by_cases ht : y ∈ tsupport g
      · exact congrArg (g y * ·) (heq ⟨hy, hs ht⟩)
      · simp only [image_eq_zero_of_notMem_tsupport ht, zero_mul]

end YauGap.Green
