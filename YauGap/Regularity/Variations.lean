module

public import YauGap.Regularity.Jet
public import YauGap.Regularity.Perturbation
public import Mathlib.Topology.Algebra.Support

/-! # The space of variations with zero boundary values -/

@[expose] public noncomputable section

namespace YauGap.Regularity

open MeasureTheory Filter Set
open scoped ContDiff Topology

variable {n : ℕ} {K : Set (E n)} [CompactSpace K]

def testJets (K : Set (E n)) [CompactSpace K] : Submodule ℝ (JetSpace K) where
  carrier := {p | ∃ f : E n → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ interior K ∧ p = jetL2 K f}
  zero_mem' := by
    refine ⟨fun _ => 0, contDiff_const, ?_, ?_⟩
    · simp [tsupport, Function.support]
    · have h := jetL2_smul (K := K) (f := fun _ => (0 : ℝ))
        (fun _ _ => contDiffAt_const) 0
      simpa only [zero_mul, zero_smul] using h.symm
  add_mem' := by
    rintro p q ⟨f, hf, hs, rfl⟩ ⟨g, hg, ht, rfl⟩
    exact ⟨fun x => f x + g x, hf.add hg, (tsupport_add f g).trans (union_subset hs ht),
      (jetL2_add (fun _ _ => hf.contDiffAt) (fun _ _ => hg.contDiffAt)).symm⟩
  smul_mem' := by
    rintro c p ⟨f, hf, hs, rfl⟩
    exact ⟨fun x => c * f x, contDiff_const.mul hf,
      (tsupport_mul_subset_right (f := fun _ => c) (g := f)).trans hs,
      (jetL2_smul (fun _ _ => hf.contDiffAt) c).symm⟩

/-- The closure is taken in the norm of values and gradients together. -/
def variations (K : Set (E n)) [CompactSpace K] : Submodule ℝ (JetSpace K) :=
  (testJets K).topologicalClosure

instance variations_complete (K : Set (E n)) [CompactSpace K] :
    CompleteSpace (variations K) :=
  (testJets K).isClosed_topologicalClosure.isComplete.completeSpace_coe

theorem smooth_mem_variations {f : E n → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ interior K) :
    jetL2 K f ∈ variations K :=
  (testJets K).le_topologicalClosure ⟨f, hf, hs, rfl⟩

theorem weak_on_variations {B : JetSpace K →L[ℝ] JetSpace K →L[ℝ] ℝ} {p : JetSpace K}
    (hw : ∀ f : E n → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ interior K → B p (jetL2 K f) = 0) :
    ∀ w : variations K, B p w.val = 0 := by
  have h : testJets K ≤ (B p).ker := by
    rintro _ ⟨f, hf, hs, rfl⟩
    exact hw f hf hs
  exact fun w => (testJets K).topologicalClosure_minimal h (B p).isClosed_ker w.property


/-- A lower bound on smooth tests gives coercivity on the Hilbert space. -/
theorem coercive_on_variations {B : JetSpace K →L[ℝ] JetSpace K →L[ℝ] ℝ} {c : ℝ}
    (hc : 0 < c)
    (h : ∀ f : E n → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ interior K →
      c * ‖jetL2 K f‖ ^ 2 ≤ B (jetL2 K f) (jetL2 K f)) :
    IsCoercive (restrictedForm (variations K).subtypeL B) := by
  let S : Set (JetSpace K) := {u | c * ‖u‖ ^ 2 ≤ B u u}
  have hs : IsClosed S := isClosed_le (continuous_const.mul (continuous_norm.pow 2))
    (B.continuous.clm_apply continuous_id)
  have hsub : (testJets K : Set (JetSpace K)) ⊆ S := by
    rintro _ ⟨f, hf, ht, rfl⟩
    exact h f hf ht
  refine ⟨c, hc, ?_⟩
  intro v
  have hv : c * ‖v.val‖ ^ 2 ≤ B v.val v.val := closure_minimal hsub hs v.property
  rw [sq, ← mul_assoc] at hv
  exact hv

theorem affine_of_smooth_approximation {p q : JetSpace K} {s t : ℕ → E n → ℝ}
    (hs : Tendsto (fun j => jetL2 K (s j)) atTop (𝓝 p))
    (ht : Tendsto (fun j => jetL2 K (t j)) atTop (𝓝 q))
    (hsc : ∀ j, ∀ x ∈ K, ContDiffAt ℝ ∞ (s j) x)
    (htc : ∀ j, ∀ x ∈ K, ContDiffAt ℝ ∞ (t j) x)
    (hd : ∀ j, ContDiff ℝ ∞ (fun x => t j x - s j x))
    (hk : ∀ j, tsupport (fun x => t j x - s j x) ⊆ interior K) :
    ∃ w : variations K, q = p + w.val := by
  have hmem : q - p ∈ variations K := by
    refine (testJets K).isClosed_topologicalClosure.mem_of_tendsto (ht.sub hs)
      (Eventually.of_forall fun j => ?_)
    change jetL2 K (t j) - jetL2 K (s j) ∈ variations K
    rw [← jetL2_sub (htc j) (hsc j)]
    exact smooth_mem_variations (hd j) (hk j)
  exact ⟨⟨_, hmem⟩, by change q = p + (q - p); abel⟩

end YauGap.Regularity
