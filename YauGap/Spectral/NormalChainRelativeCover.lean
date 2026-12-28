module

public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace YauGap.Spectral

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- The exceptional centers for the relative radial divergence budget. -/
def normalChainBadCenters (η ξ : Measure X) (A : ℝ≥0∞) (R : ℝ) : Set X :=
  {x | ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ A * η (ball x r) < ξ (ball x r)}

/-- The strict radial test can use rational radii. Countable reduction is
needed because the complement of the exceptional set carries the
restricted moving trace measure. -/
theorem normal_chain_bad_centers_measurable (η ξ : Measure X) [SFinite η] [SFinite ξ]
    (A : ℝ≥0∞) (R : ℝ) : MeasurableSet (normalChainBadCenters η ξ A R) := by
  let Q := {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) ≤ R}
  let E (q : Q) := {x | A * η (ball x (q.val : ℝ)) < ξ (ball x (q.val : ℝ))}
  have hBall (μ : Measure X) [SFinite μ] (r : ℝ) : Measurable (fun x => μ (ball x r)) := by
    have h := measurable_measure_prodMk_left (ν := μ)
      (measurableSet_lt (measurable_snd.dist measurable_fst) (measurable_const (a := r)))
    exact h
  have hEq : normalChainBadCenters η ξ A R = ⋃ q, E q := by
    ext x
    constructor
    · rintro ⟨r, hr, hR, hBad⟩
      let Qr := {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < r}
      let B (q : Qr) := ball x (q.val : ℝ)
      have hCover : (⋃ q, B q) = ball x r := by
        ext y
        constructor
        · intro hy
          obtain ⟨q, hq⟩ := mem_iUnion.mp hy
          exact ball_subset_ball q.2.2.le hq
        · intro hy
          obtain ⟨q, hlo, hhi⟩ := exists_rat_btwn (show dist y x < r from hy)
          exact mem_iUnion.mpr ⟨⟨q, (dist_nonneg : 0 ≤ dist y x).trans_lt hlo, hhi⟩, hlo⟩
      have hDir : Directed (· ⊆ ·) B := by
        intro p q
        rcases le_total (p.val : ℝ) (q.val : ℝ) with hpq | hqp
        · exact ⟨q, ball_subset_ball hpq, Subset.rfl⟩
        · exact ⟨p, Subset.rfl, ball_subset_ball hqp⟩
      have hξ := hDir.measure_iUnion (μ := ξ)
      rw [hCover] at hξ
      rw [hξ] at hBad
      obtain ⟨q, hq⟩ := lt_iSup_iff.mp hBad
      refine mem_iUnion.mpr ⟨⟨q.val, q.2.1, q.2.2.le.trans hR⟩, ?_⟩
      exact ((mul_le_mul_right (measure_mono (ball_subset_ball q.2.2.le)) A).trans_lt hq)
    · intro hx
      obtain ⟨q, hq⟩ := mem_iUnion.mp hx
      exact ⟨q.val, q.2.1, q.2.2, hq⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun q => measurableSet_lt
    (measurable_const.mul (hBall η q.val)) (hBall ξ q.val)

/-- The relative weak covering estimate needed for the moving trace.
Besicovitch selects a dimensional number of disjoint families without
requiring either moving measure to be doubling. -/
theorem normal_chain_relative_bad_center_bound [HasBesicovitchCovering X] :
    ∃ N : ℕ, ∀ (η ξ : Measure X) (A : ℝ≥0∞) (R : ℝ),
      A * η (normalChainBadCenters η ξ A R) ≤ (N : ℝ≥0∞) * ξ univ := by
  classical
  obtain ⟨N, τ, hτ, hN⟩ := HasBesicovitchCovering.no_satelliteConfig (X := X)
  refine ⟨N, fun η ξ A R => ?_⟩
  let S := normalChainBadCenters η ξ A R
  have hBall (x : S) : ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      A * η (ball x.val r) < ξ (ball x.val r) := x.property
  choose r hPos hR hMass using hBall
  let p : Besicovitch.BallPackage S X := ⟨Subtype.val, r, hPos, R, hR⟩
  obtain ⟨D, hDis, hCover⟩ := Besicovitch.exist_disjoint_covering_families hτ hN p
  let B (x : S) := ball (x : X) (r x)
  have hBdis (i : Fin N) : (D i).PairwiseDisjoint B :=
    (hDis i).mono (fun _ => ball_subset_closedBall)
  have hUnion : S ⊆ ⋃ i : Fin N, ⋃ j ∈ D i, B j := by
    intro x hx
    exact hCover ⟨⟨x, hx⟩, rfl⟩
  have hColor (i : Fin N) : A * η (⋃ j ∈ D i, B j) ≤ ξ univ := by
    have hCount := (hBdis i).countable_of_isOpen (fun _ _ => isOpen_ball)
      (fun j _ => ⟨j.val, mem_ball_self (hPos j)⟩)
    let : Countable (D i) := hCount.to_subtype
    have hBi : (⋃ j ∈ D i, B j) = ⋃ j : D i, B j :=
      (iUnion_subtype (fun j => j ∈ D i) (fun j => B j.val)).symm
    rw [hBi, measure_iUnion ((hBdis i).subtype _ _) (fun _ => measurableSet_ball),
      ← ENNReal.tsum_mul_left]
    calc
      _ ≤ ∑' j : D i, ξ (B j) := tsum_le_tsum fun j => (hMass j.val).le
      _ = ξ (⋃ j : D i, B j) :=
        (measure_iUnion ((hBdis i).subtype _ _) (fun _ => measurableSet_ball)).symm
      _ ≤ _ := measure_mono (subset_univ _)
  calc
    A * η S ≤ A * ∑' i : Fin N, η (⋃ j ∈ D i, B j) :=
      mul_le_mul_right ((measure_mono hUnion).trans (measure_iUnion_le _)) _
    _ = ∑' i : Fin N, A * η (⋃ j ∈ D i, B j) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' _ : Fin N, ξ univ := tsum_le_tsum hColor
    _ = _ := by simp [tsum_fintype, nsmul_eq_mul]

end YauGap.Spectral
