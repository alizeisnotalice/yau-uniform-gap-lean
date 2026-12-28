module

public import YauGap.Rellich.Discretization
public import YauGap.Rellich.Surface
public import YauGap.RayleighHilbert
public import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-! # The compact inclusion into surface L²

At this stage the domain consists of smooth restrictions equipped with a
bound on both their L² mass and their tangential energy. The closure is
taken in the actual L² space for the normalized Hausdorff area. -/

@[expose] public noncomputable section

namespace YauGap.Rellich

open MeasureTheory Set Filter
open scoped ContDiff Topology

variable {n : ℕ} {M : Set (E (n + 2))}

theorem energy_sub_le (hM : Hypersurface M) {f g : E (n + 2) → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    dirichletEnergy M (fun x => f x - g x) ≤
      2 * dirichletEnergy M f + 2 * dirichletEnergy M g := by
  rw [← surfaceGradientL2_norm_sub_sq hM hf hg,
    ← surfaceGradientL2_norm_sq hM hf, ← surfaceGradientL2_norm_sq hM hg]
  let u := surfaceGradientL2 hM f hf
  let v := surfaceGradientL2 hM g hg
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2).trans ?_
  change (‖u‖ + ‖v‖)^2 ≤ 2 * ‖u‖^2 + 2 * ‖v‖^2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- Smooth restrictions with simultaneous mass and energy bounds. -/
def boundedRestrictions (hM : Hypersurface M) (A B : ℝ) :
    Set (Lp ℝ 2 (surfaceMeasure M)) :=
  {u | ∃ (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f), u = surfaceL2 hM f hf.continuous ∧
    surfaceMass M f ≤ A ∧ dirichletEnergy M f ≤ B}

theorem totallyBounded_restrictions (hM : Hypersurface M) (A B : ℝ) :
    TotallyBounded (boundedRestrictions hM A B) := by
  classical
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  let K := boundedRestrictions hM A B
  have hchoice (u : K) : ∃ (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f),
      u.val = surfaceL2 hM f hf.continuous ∧ surfaceMass M f ≤ A ∧ dirichletEnergy M f ≤ B :=
    u.property
  choose f hf hprop using hchoice
  have hd : 0 < 4 * |B| + 1 := by positivity
  refine totallyBounded_of_finiteMeans (surface_finiteMeans hM) f
    (fun u => integrable_test_pair hM _ (hf u)) ?_ (fun u v => (hf u).sub (hf v))
    hd (B := A) (fun u => (hprop u).2.1) ?_
  · intro u v
    have hm : ∀ᵐ x ∂surfaceMeasure M, x ∈ M := ae_restrict_mem hM.1.measurableSet
    rw [(hprop u).1, (hprop v).1, dist_eq_norm, surfaceL2_norm_sub_sq,
      surfaceMass, integral_eq_setIntegral hm]
  · intro u v
    refine (energy_sub_le hM ((hf u).of_le (by simp)) ((hf v).of_le (by simp))).trans ?_
    linarith [(hprop u).2.2, (hprop v).2.2, le_abs_self B]

theorem compact_closure_restrictions (hM : Hypersurface M) (A B : ℝ) :
    IsCompact (closure (boundedRestrictions hM A B)) :=
  (totallyBounded_restrictions hM A B).closure.isCompact_of_isClosed isClosed_closure

/-- Every smooth sequence bounded in mass and energy has a subsequence converging
strongly in surface L². There is no assumption on the pointwise size of the tests. -/
theorem exists_surfaceL2_subsequence (hM : Hypersurface M)
    (f : ℕ → E (n+2) → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i)) {A B : ℝ}
    (hA : ∀ i, surfaceMass M (f i) ≤ A) (hB : ∀ i, dirichletEnergy M (f i) ≤ B) :
    ∃ g : Lp ℝ 2 (surfaceMeasure M), ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun j => surfaceL2 hM (f (k j)) (hf (k j)).continuous) atTop (𝓝 g) := by
  let u := fun i => surfaceL2 hM (f i) (hf i).continuous
  have hu (i) : u i ∈ boundedRestrictions hM A B :=
    ⟨f i, hf i, rfl, hA i, hB i⟩
  obtain ⟨g, _, k, hk, ht⟩ := (compact_closure_restrictions hM A B).tendsto_subseq
    (fun i => subset_closure (hu i))
  exact ⟨g, k, hk, ht⟩

end YauGap.Rellich
