module

public import YauGap.Robin.WallMass

/-! # Paired volume jets and wall traces

Both components of each test come from a single smooth function. The closure
retains this constraint without requiring a separate flat trace inequality.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Function Set
open scoped ContDiff Topology

namespace YauGap.Robin

open Regularity

variable {m n : ℕ} {K : Set (E m)} {D : Set (E n)} {f g : E m → ℝ}

abbrev PairSpace (K : Set (E m)) (D : Set (E n)) :=
  WithLp 2 (JetSpace K × ValueSpace D)

def bulk (K : Set (E m)) (D : Set (E n)) : PairSpace K D →L[ℝ] JetSpace K :=
  WithLp.fstL 2 ℝ _ _

def trace (K : Set (E m)) (D : Set (E n)) : PairSpace K D →L[ℝ] ValueSpace D :=
  WithLp.sndL 2 ℝ _ _

variable [CompactSpace K] [CompactSpace D] (A : E n →L[ℝ] E m)

def pairL2 (K : Set (E m)) (D : Set (E n)) [CompactSpace K] [CompactSpace D]
    (A : E n →L[ℝ] E m) (f : E m → ℝ) : PairSpace K D :=
  WithLp.toLp 2 (jetL2 K f, valL2 D (f ∘ A))

theorem pairL2_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    pairL2 K D A (fun x => f x + g x) = pairL2 K D A f + pairL2 K D A g := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact jetL2_add (fun _ _ => hf.contDiffAt) (fun _ _ => hg.contDiffAt)
  · exact (congrArg (jetValueL2 D) (jetL2_add (fun _ _ => (hf.comp A.contDiff).contDiffAt)
      (fun _ _ => (hg.comp A.contDiff).contDiffAt))).trans (map_add _ _ _)

theorem pairL2_smul (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    pairL2 K D A (fun x => c * f x) = c • pairL2 K D A f := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact jetL2_smul (fun _ _ => hf.contDiffAt) c
  · exact (congrArg (jetValueL2 D) (jetL2_smul
      (fun _ _ => (hf.comp A.contDiff).contDiffAt) c)).trans (map_smul _ _ _)

theorem pairL2_sub (hA : MapsTo A D K) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) :
    pairL2 K D A (fun x => f x - g x) = pairL2 K D A f - pairL2 K D A g := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact jetL2_sub hf hg
  · exact valL2_sub (fun x hx => (hf _ (hA hx)).comp x A.contDiff.contDiffAt)
      (fun x hx => (hg _ (hA hx)).comp x A.contDiff.contDiffAt)

def testPairs (K : Set (E m)) (D : Set (E n)) [CompactSpace K] [CompactSpace D]
    (A : E n →L[ℝ] E m) : Submodule ℝ (PairSpace K D) where
  carrier := {p | ∃ f : E m → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ interior K ∧ p = pairL2 K D A f}
  zero_mem' := by
    refine ⟨fun _ => 0, contDiff_const, ?_, ?_⟩
    · simp [tsupport, Function.support]
    · have h := pairL2_smul (K := K) (D := D) A (f := fun _ => 0) contDiff_const 0
      simpa only [zero_mul, zero_smul] using h.symm
  add_mem' := by
    rintro p q ⟨f, hf, hs, rfl⟩ ⟨g, hg, ht, rfl⟩
    exact ⟨fun x => f x + g x, hf.add hg, (tsupport_add f g).trans (union_subset hs ht),
      (pairL2_add A hf hg).symm⟩
  smul_mem' := by
    rintro c p ⟨f, hf, hs, rfl⟩
    exact ⟨fun x => c * f x, contDiff_const.mul hf,
      (tsupport_mul_subset_right (f := fun _ => c) (g := f)).trans hs,
      (pairL2_smul A hf c).symm⟩

/-- The closure is taken in the norm of bulk jets and wall values together. -/
def pairVariations (K : Set (E m)) (D : Set (E n)) [CompactSpace K] [CompactSpace D]
    (A : E n →L[ℝ] E m) : Submodule ℝ (PairSpace K D) :=
  (testPairs K D A).topologicalClosure

instance pairVariations_complete (K : Set (E m)) (D : Set (E n)) [CompactSpace K] [CompactSpace D]
    (A : E n →L[ℝ] E m) :
    CompleteSpace (pairVariations K D A) :=
  (testPairs K D A).isClosed_topologicalClosure.isComplete.completeSpace_coe

theorem smooth_mem_variations {f : E m → ℝ}
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ interior K) :
    pairL2 K D A f ∈ pairVariations K D A :=
  (testPairs K D A).le_topologicalClosure ⟨f, hf, hs, rfl⟩

theorem weak_on_variations {B : PairSpace K D →L[ℝ] PairSpace K D →L[ℝ] ℝ} {p : PairSpace K D}
    (hw : ∀ f : E m → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ interior K → B p (pairL2 K D A f) = 0) :
    ∀ w : pairVariations K D A, B p w.val = 0 := by
  have h : testPairs K D A ≤ (B p).ker := by
    rintro _ ⟨f, hf, hs, rfl⟩
    exact hw f hf hs
  exact fun w => (testPairs K D A).topologicalClosure_minimal h (B p).isClosed_ker w.property


/-- A lower bound on smooth tests gives coercivity on the Hilbert space. -/
theorem coercive_on_variations {B : PairSpace K D →L[ℝ] PairSpace K D →L[ℝ] ℝ} {c : ℝ}
    (hc : 0 < c)
    (h : ∀ f : E m → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ interior K →
      c * ‖pairL2 K D A f‖ ^ 2 ≤ B (pairL2 K D A f) (pairL2 K D A f)) :
    IsCoercive (restrictedForm (pairVariations K D A).subtypeL B) := by
  let S : Set (PairSpace K D) := {u | c * ‖u‖ ^ 2 ≤ B u u}
  have hs : IsClosed S := isClosed_le (continuous_const.mul (continuous_norm.pow 2))
    (B.continuous.clm_apply continuous_id)
  have hsub : (testPairs K D A : Set (PairSpace K D)) ⊆ S := by
    rintro _ ⟨f, hf, ht, rfl⟩
    exact h f hf ht
  refine ⟨c, hc, ?_⟩
  intro v
  have hv : c * ‖v.val‖ ^ 2 ≤ B v.val v.val := closure_minimal hsub hs v.property
  rw [sq, ← mul_assoc] at hv
  exact hv

theorem affine_of_smooth_approximation (hA : MapsTo A D K) {p q : PairSpace K D} {s t : ℕ → E m → ℝ}
    (hs : Tendsto (fun j => pairL2 K D A (s j)) atTop (𝓝 p))
    (ht : Tendsto (fun j => pairL2 K D A (t j)) atTop (𝓝 q))
    (hsc : ∀ j, ∀ x ∈ K, ContDiffAt ℝ ∞ (s j) x)
    (htc : ∀ j, ∀ x ∈ K, ContDiffAt ℝ ∞ (t j) x)
    (hd : ∀ j, ContDiff ℝ ∞ (fun x => t j x - s j x))
    (hk : ∀ j, tsupport (fun x => t j x - s j x) ⊆ interior K) :
    ∃ w : pairVariations K D A, q = p + w.val := by
  have hmem : q - p ∈ pairVariations K D A := by
    refine (testPairs K D A).isClosed_topologicalClosure.mem_of_tendsto (ht.sub hs)
      (Eventually.of_forall fun j => ?_)
    change pairL2 K D A (t j) - pairL2 K D A (s j) ∈ pairVariations K D A
    rw [← pairL2_sub A hA (htc j) (hsc j)]
    exact smooth_mem_variations A (hd j) (hk j)
  exact ⟨⟨_, hmem⟩, by change q = p + (q - p); abel⟩

end YauGap.Robin
