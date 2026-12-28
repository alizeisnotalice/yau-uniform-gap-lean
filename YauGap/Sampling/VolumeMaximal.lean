module

public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory Metric Set
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- The centered maximal function on a prescribed countable family of radii.
The family can include all fixed enlargements of the sampling scales. -/
noncomputable def centeredVolumeMaximal
    (ν : Measure X) (radius : ℕ → ℝ) (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨆ j, (∫⁻ y in ball x (radius j), f y ∂ν) / ν (ball x (radius j))

/-- Ball averages with nonnegative Borel integrand are measurable in the center. -/
theorem measurable_setLIntegral_openBall (ν : Measure X) [SFinite ν]
    (f : X → ℝ≥0∞) (hf : Measurable f) (r : ℝ) :
    Measurable (fun x => ∫⁻ y in ball x r, f y ∂ν) := by
  classical
  let U : Set (X × X) := {p | dist p.2 p.1 < r}
  let F := U.indicator (fun p => f p.2)
  have hU : MeasurableSet U := measurableSet_lt
    (measurable_snd.dist measurable_fst) measurable_const
  have hF : Measurable F := (hf.comp measurable_snd).indicator hU
  convert hF.lintegral_prod_right' (ν := ν) using 1
  ext x
  rw [← lintegral_indicator measurableSet_ball]
  apply lintegral_congr
  intro y
  simp only [F, U, indicator_apply, mem_ofPred_eq, mem_ball]

/-- Measurability of the countable maximal function, including small radii. -/
theorem measurable_centeredVolumeMaximal (ν : Measure X) [SFinite ν]
    (radius : ℕ → ℝ) (f : X → ℝ≥0∞) (hf : Measurable f) :
    Measurable (centeredVolumeMaximal ν radius f) := by
  apply Measurable.iSup
  intro j
  apply (measurable_setLIntegral_openBall ν f hf _).div
  simpa only [lintegral_const, Measure.restrict_apply_univ, one_mul] using
    measurable_setLIntegral_openBall ν (fun _ => (1 : ℝ≥0∞)) measurable_const (radius j)

omit [SecondCountableTopology X] [BorelSpace X] in
/-- The centered maximal function is bounded by a uniform bound for the
integrand, provided every ball in its defining family has positive volume. -/
theorem centeredVolumeMaximal_le_const (ν : Measure X) [IsFiniteMeasure ν]
    (radius : ℕ → ℝ) (hvol : ∀ x j, ν (ball x (radius j)) ≠ 0)
    (f : X → ℝ≥0∞) (L : ℝ≥0∞) (hf : ∀ x, f x ≤ L) (x : X) :
    centeredVolumeMaximal ν radius f x ≤ L := by
  apply iSup_le
  intro j
  have hfinite := measure_ne_top ν (ball x (radius j))
  calc
    (∫⁻ y in ball x (radius j), f y ∂ν) / ν (ball x (radius j)) ≤
        (∫⁻ _ in ball x (radius j), L ∂ν) / ν (ball x (radius j)) :=
      ENNReal.div_le_div_right (lintegral_mono hf) _
    _ = L := by
      rw [lintegral_const, Measure.restrict_apply_univ,
        ENNReal.mul_div_cancel_right (hvol x j) hfinite]

/-- A fourfold Vitali selection proves the weak maximal bound using only
the indicated ball volume ratios. No mass lower bound is required for
any of the hypersurface measures used elsewhere. -/
theorem centeredVolumeMaximal_weak (ν : Measure X) [IsFiniteMeasure ν]
    (radius : ℕ → ℝ) (R : ℝ) (hr : ∀ j, 0 < radius j ∧ radius j ≤ R)
    (hvol : ∀ x j, ν (ball x (radius j)) ≠ 0) (D : ℝ≥0∞)
    (hdoubling : ∀ x j, ν (ball x (4 * radius j)) ≤ D * ν (ball x (radius j)))
    (f : X → ℝ≥0∞) (level : ℝ≥0∞) (hlevel₀ : level ≠ 0) (hleveltop : level ≠ ∞) :
    level * ν {x | level < centeredVolumeMaximal ν radius f x} ≤ D * ∫⁻ x, f x ∂ν := by
  classical
  let Bad : Set X := {x | level < centeredVolumeMaximal ν radius f x}
  have hex (x : Bad) : ∃ j, level < (∫⁻ y in ball x.1 (radius j), f y ∂ν) /
      ν (ball x.1 (radius j)) := lt_iSup_iff.1 x.property
  choose ix hix using hex
  rcases Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    (univ : Set Bad) Subtype.val (fun x => radius (ix x)) R (fun x _ => (hr (ix x)).2)
    4 (by norm_num) with ⟨u, _, hdisjoint, hcover⟩
  have hu := hdisjoint.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun x _ => ⟨x.1, mem_ball_self (hr (ix x)).1⟩)
  letI : Countable u := hu.to_subtype
  let b (x : u) := ball x.1.1 (radius (ix x.1))
  let b4 (x : u) := ball x.1.1 (4 * radius (ix x.1))
  have hsub : Bad ⊆ ⋃ x : u, b4 x := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hcover ⟨x, hx⟩ (mem_univ _)
    exact mem_iUnion.2 ⟨⟨y, hy⟩, hxy (mem_ball_self (hr (ix ⟨x, hx⟩)).1)⟩
  have hmass (x : u) : level * ν (b x) ≤ ∫⁻ y in b x, f y ∂ν := by
    exact ((ENNReal.lt_div_iff_mul_lt (Or.inl (hvol x.1.1 (ix x.1)))
      (Or.inl (measure_ne_top ν _))).1 (hix x.1)).le
  calc
    level * ν Bad ≤ level * ∑' x : u, ν (b4 x) :=
      mul_le_mul_right ((measure_mono hsub).trans (measure_iUnion_le b4)) _
    _ = ∑' x : u, level * ν (b4 x) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' x : u, D * (∫⁻ y in b x, f y ∂ν) := by
      apply tsum_le_tsum
      intro x
      calc
        level * ν (b4 x) ≤ level * (D * ν (b x)) := mul_le_mul_right (hdoubling x.1.1 (ix x.1)) _
        _ = D * (level * ν (b x)) := by rw [mul_left_comm]
        _ ≤ D * (∫⁻ y in b x, f y ∂ν) := mul_le_mul_right (hmass x) _
    _ = D * (∫⁻ y in ⋃ x : u, b x, f y ∂ν) := by
      rw [lintegral_iUnion (fun _ => measurableSet_ball) (hdisjoint.subtype _ _),
        ENNReal.tsum_mul_left]
    _ ≤ D * ∫⁻ y, f y ∂ν := mul_le_mul_right (setLIntegral_le_lintegral _ _) _

/-- Truncation at the half threshold is what permits a strong bound for
exponents greater than one. This statement retains the truncated
integral on the right. -/
theorem centeredVolumeMaximal_truncated_weak (ν : Measure X) [IsFiniteMeasure ν]
    (radius : ℕ → ℝ) (R : ℝ) (hr : ∀ j, 0 < radius j ∧ radius j ≤ R)
    (hvol : ∀ x j, ν (ball x (radius j)) ≠ 0) (D : ℝ≥0∞)
    (hdoubling : ∀ x j, ν (ball x (4 * radius j)) ≤ D * ν (ball x (radius j)))
    (f : X → ℝ≥0∞) (hf : Measurable f) (level : ℝ≥0∞) (hlevel₀ : level ≠ 0)
    (hleveltop : level ≠ ∞) :
    (level / 2) * ν {x | level < centeredVolumeMaximal ν radius f x} ≤
      D * ∫⁻ x in {y | level / 2 < f y}, f x ∂ν := by
  classical
  let t : ℝ≥0∞ := level / 2
  let E := {x | t < f x}
  let g := E.indicator f
  have hE : MeasurableSet E := measurableSet_lt measurable_const hf
  have hg := hf.indicator hE
  have ht0 : t ≠ 0 := by simp [t, ENNReal.div_eq_inv_mul, hlevel₀]
  have httop : t ≠ ∞ := by
    exact (ENNReal.div_lt_top hleveltop (by norm_num)).ne
  have htt : t + t = level := by
    rw [← two_mul, mul_comm, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
  have hfg (x : X) : f x ≤ g x + t := by
    by_cases hx : x ∈ E
    · simpa only [g, indicator_of_mem hx] using (le_self_add : f x ≤ f x + t)
    · have hxt : f x ≤ t := le_of_not_gt hx
      simpa only [g, indicator_of_notMem hx, zero_add] using hxt
  have hsub : {x | level < centeredVolumeMaximal ν radius f x} ⊆
      {x | t < centeredVolumeMaximal ν radius g x} := by
    intro x hx
    change level < centeredVolumeMaximal ν radius f x at hx
    change t < centeredVolumeMaximal ν radius g x
    by_contra! hle
    have havg (j : ℕ) : (∫⁻ y in ball x (radius j), g y ∂ν) /
        ν (ball x (radius j)) ≤ t := (le_iSup _ j).trans hle
    have hfavg (j : ℕ) : (∫⁻ y in ball x (radius j), f y ∂ν) /
        ν (ball x (radius j)) ≤ level := by
      calc
        (∫⁻ y in ball x (radius j), f y ∂ν) / ν (ball x (radius j)) ≤
            (∫⁻ y in ball x (radius j), g y + t ∂ν) / ν (ball x (radius j)) :=
          ENNReal.div_le_div_right (lintegral_mono hfg) _
        _ = (∫⁻ y in ball x (radius j), g y ∂ν) / ν (ball x (radius j)) + t := by
          rw [lintegral_add_left hg, ENNReal.add_div, lintegral_const,
            Measure.restrict_apply_univ,
            ENNReal.mul_div_cancel_right (hvol x j) (measure_ne_top ν _)]
        _ ≤ level := by simpa only [htt] using add_le_add_left (havg j) t
    exact (not_lt_of_ge (iSup_le hfavg)) hx
  calc
    t * ν {x | level < centeredVolumeMaximal ν radius f x} ≤
        t * ν {x | t < centeredVolumeMaximal ν radius g x} := mul_le_mul_right (measure_mono hsub) _
    _ ≤ D * ∫⁻ x, g x ∂ν := centeredVolumeMaximal_weak ν radius R hr hvol D hdoubling g t ht0 httop
    _ = _ := by rw [lintegral_indicator hE]

end YauGap.Sampling
