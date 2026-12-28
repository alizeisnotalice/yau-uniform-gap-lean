module

public import YauGap.Definitions
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Support

/-! # Localization of smooth tests near a compact set

Successive bump functions split the test into terms supported in single
neighborhoods and a term vanishing on a neighborhood of the compact set. -/

@[expose] public noncomputable section

namespace YauGap.Green

open Filter Set Metric
open scoped Topology ContDiff

variable {d : ℕ} {M : Set (E d)}

/-- A smooth multiplier supported inside the region where a factor is smooth
gives a smooth product on the whole space. -/
theorem contDiff_mul_of_tsupport {f g : E d → ℝ} (hg : ContDiff ℝ ∞ g)
    (hf : ∀ x ∈ tsupport g, ContDiffAt ℝ ∞ f x) :
    ContDiff ℝ ∞ (fun x => g x * f x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport g
  · exact hg.contDiffAt.mul (hf x hx)
  apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
  simp only [hy, Pi.zero_apply, zero_mul]

/-- Localize a property additive in the ambient test function. -/
theorem localize_test (hc : IsCompact M) (P : (E d → ℝ) → Prop)
    (hzero : ∀ g, ContDiff ℝ ∞ g → Disjoint M (tsupport g) → P g)
    (hadd : ∀ g h, ContDiff ℝ ∞ g → ContDiff ℝ ∞ h → P g → P h →
      P (fun y => g y + h y))
    (hloc : ∀ x ∈ M, ∃ O, IsOpen O ∧ x ∈ O ∧
      ∀ g, ContDiff ℝ ∞ g → tsupport g ⊆ O → P g)
    (g : E d → ℝ) (hg : ContDiff ℝ ∞ g) : P g := by
  classical
  have hchoices (x : M) : ∃ f : ContDiffBump x.val, ∀ g : E d → ℝ,
      ContDiff ℝ ∞ g → tsupport g ⊆ tsupport f → P g := by
    obtain ⟨O, ho, hx, hO⟩ := hloc x x.property
    obtain ⟨r, hr, hro⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
    let f : ContDiffBump x.val := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
    refine ⟨f, fun g hg hs => hO g hg (hs.trans ?_)⟩
    rw [f.tsupport_eq]
    exact hro
  choose b hb using hchoices
  let W (x : M) := ball x.val (b x).rIn
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover W (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (b ⟨x, hx⟩).rIn_pos⟩)
  suffices ∀ t : Finset M, ∀ u, ContDiff ℝ ∞ u →
      M ∩ tsupport u ⊆ ⋃ i ∈ t, W i → P u from
    this s g hg (inter_subset_left.trans hs)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro u hu h
    apply hzero u hu
    apply Set.disjoint_left.mpr
    intro y hy hyu
    simpa using h (show y ∈ M ∩ tsupport u from ⟨hy, hyu⟩)
  | @insert i t _ ih =>
    intro u hu h
    rw [Finset.set_biUnion_insert] at h
    let p (y : E d) := b i y * u y
    let q (y : E d) := (1 - b i y) * u y
    have hp : ContDiff ℝ ∞ p := (b i).contDiff.mul hu
    have hq : ContDiff ℝ ∞ q := (contDiff_const.sub (b i).contDiff).mul hu
    have hPp : P p := hb i p hp (tsupport_mul_subset_left (g := u) (f := b i))
    have hPq : P q := by
      apply ih q hq
      rintro y ⟨hy, hyq⟩
      have hyu : y ∈ tsupport u :=
        tsupport_mul_subset_right (f := fun z => 1 - b i z) (g := u) hyq
      rcases h ⟨hy, hyu⟩ with hyW | hrest
      · exfalso
        refine (show y ∉ tsupport q from ?_) hyq
        apply notMem_tsupport_iff_eventuallyEq.mpr
        filter_upwards [(b i).eventuallyEq_one_of_mem_ball hyW] with z hz
        simp [q, hz]
      · exact hrest
    have heq : (fun y => p y + q y) = u := by
      funext y
      dsimp [p, q]
      ring
    rw [← heq]
    exact hadd p q hp hq hPp hPq

end YauGap.Green
