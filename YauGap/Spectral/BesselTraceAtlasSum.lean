module

public import YauGap.Spectral.BesselTraceAtlas
public import YauGap.Spectral.BesselTraceChart
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

open Function MeasureTheory Metric Set
open scoped ENNReal

namespace YauGap.Spectral

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- An ambient smooth cutoff centered at a point of the sphere. -/
noncomputable def besselTraceAtlasBump (x : BesselTraceSphere F) : ContDiffBump (x : F) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- The true normalized partition for a finite cover by chord balls.
Each numerator is a smooth ambient bump. -/
noncomputable def besselTraceAtlasWeight (s : Finset (BesselTraceSphere F))
    (j : s) (x : BesselTraceSphere F) : ℝ :=
  besselTraceAtlasBump j.val (x : F) / ∑ i : s, besselTraceAtlasBump i.val (x : F)

theorem bessel_trace_atlas_weight_continuous (s : Finset (BesselTraceSphere F))
    (hCover : (univ : Set (BesselTraceSphere F)) ⊆ ⋃ x ∈ s, ball x (1 / 4)) (j : s) :
    Continuous (besselTraceAtlasWeight s j) := by
  have hNum (i : s) : Continuous (fun y : BesselTraceSphere F =>
      besselTraceAtlasBump i.val (y : F)) :=
    (besselTraceAtlasBump i.val).continuous.comp continuous_subtypeVal
  refine (hNum j).div (continuous_finsetSum _ fun i _ => hNum i) (fun x => ?_)
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hCover (mem_univ x))
  let i : s := ⟨y, hy⟩
  have hPos : 0 < besselTraceAtlasBump i.val (x : F) :=
    (besselTraceAtlasBump i.val).pos_of_mem_ball hxy
  exact (hPos.trans_le (Finset.single_le_sum (f := fun j : s => besselTraceAtlasBump j.val (x : F))
    (fun j _ => (besselTraceAtlasBump j.val).nonneg) (Finset.mem_univ i))).ne'

theorem bessel_trace_atlas_weight_sum (s : Finset (BesselTraceSphere F))
    (hCover : (univ : Set (BesselTraceSphere F)) ⊆ ⋃ x ∈ s, ball x (1 / 4))
    (x : BesselTraceSphere F) :
    (∑ j : s, besselTraceAtlasWeight s j x) = 1 := by
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hCover (mem_univ x))
  let i : s := ⟨y, hy⟩
  have hPos : 0 < besselTraceAtlasBump i.val (x : F) :=
    (besselTraceAtlasBump i.val).pos_of_mem_ball hxy
  have hN : (∑ j : s, besselTraceAtlasBump j.val (x : F)) ≠ 0 :=
    (hPos.trans_le (Finset.single_le_sum (f := fun j : s => besselTraceAtlasBump j.val (x : F))
      (fun j _ => (besselTraceAtlasBump j.val).nonneg) (Finset.mem_univ i))).ne'
  simp only [besselTraceAtlasWeight, ← Finset.sum_div, div_self hN]

omit [MeasurableSpace F] [BorelSpace F] in
theorem bessel_trace_atlas_weight_zero (s : Finset (BesselTraceSphere F))
    (j : s) (x : BesselTraceSphere F) (hx : x ∉ range (besselTraceAtlasMap j.val)) :
    besselTraceAtlasWeight s j x = 0 := by
  have hDist : (besselTraceAtlasBump j.val).rOut ≤ dist (x : F) (j.val : F) :=
    le_of_not_gt (fun h => hx (bessel_trace_atlas_ball_subset j.val h))
  rw [besselTraceAtlasWeight, (besselTraceAtlasBump j.val).zero_of_le_dist hDist, zero_div]

/-- Finite gluing of squared trace inequalities for the measured
partition pieces. -/
theorem bessel_trace_finite_sum {ι S : Type*} [Fintype ι] [MeasurableSpace S]
    (η : Measure S) (u : ι → S → ℝ) (hu : ∀ j, Measurable (u j))
    (K : ℝ≥0∞) (C e : ι → ℝ≥0∞)
    (hTrace : ∀ j, (∫⁻ x, ENNReal.ofReal (‖u j x‖^2) ∂η) ≤ C j * K * e j) :
    (∫⁻ x, ENNReal.ofReal (‖∑ j, u j x‖^2) ∂η) ≤
      ((Fintype.card ι : ℝ≥0∞) * ∑ j, C j) * K * ∑ j, e j := by
  let q (j : ι) (x : S) := ENNReal.ofReal (‖u j x‖ ^ 2)
  let m := (Fintype.card ι : ℝ≥0∞)
  have hQ (j : ι) : Measurable (q j) := ((hu j).norm.pow_const _).ennreal_ofReal
  have hQSum : Measurable (fun x => ∑ j, q j x) := Finset.measurable_sum _ fun j _ => hQ j
  have hPoint (x : S) : ENNReal.ofReal (‖∑ j, u j x‖^2) ≤ m * ∑ j, q j x := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun j => u j x)
    simp only [Finset.card_univ] at h
    simp only [Real.norm_eq_abs, sq_abs, q, m]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (u i x)),
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h
  calc
    _ ≤ ∫⁻ x, m * ∑ j, q j x ∂η := lintegral_mono hPoint
    _ = m * ∑ j, ∫⁻ x, q j x ∂η := by
      rw [lintegral_const_mul _ hQSum, lintegral_finsetSum _ fun j _ => hQ j]
    _ ≤ m * ∑ j, C j * K * e j :=
      mul_le_mul_right (Finset.sum_le_sum fun j _ => hTrace j) _
    _ ≤ m * ∑ j, (∑ i, C i) * K * e j := by
      refine mul_le_mul_right (Finset.sum_le_sum fun j _ => ?_) _
      exact mul_le_mul_left (mul_le_mul_left (Finset.single_le_sum (fun _ _ => zero_le)
        (Finset.mem_univ j)) _) _
    _ = _ := by simp only [← Finset.mul_sum, mul_assoc, m]

set_option maxHeartbeats 600000 in
/-- Uniform spherical trace on the actual finite graph atlas, as a
quadratic bound in the Euclidean potential data of the partition pieces. -/
theorem bessel_trace_sphere_from_chart_potentials (n : ℕ) (hn : 0 < n)
    (hDim : Module.finrank ℝ F = (n+1)+1) {β : ℝ} (hβ₀ : 1/2 < β) (hβ₁ : β < 1) :
    ∃ (s : Finset (BesselTraceSphere F)) (C : ℝ≥0∞), C ≠ ∞ ∧
      (univ : Set (BesselTraceSphere F)) ⊆ (⋃ x ∈ s, ball x (1/4)) ∧
      ∀ (η : Measure (BesselTraceSphere F)) (K : ℝ), 0 ≤ K →
        (∀ x r, 0 < r → r ≤ 1 → η (ball x r) ≤ ENNReal.ofReal (K*r^n)) →
        ∀ (a : BesselTraceSphere F → ℝ)
          (f : ∀ j : s, ((ℝ ∙ (j.val : F))ᗮ : Submodule ℝ F) → ℝ),
          Measurable a → (∀ j, Measurable (f j)) →
          (∀ (j : s) (z : BesselTraceDisk j.val),
            besselTraceAtlasWeight s j (besselTraceAtlasMap j.val z) *
                a (besselTraceAtlasMap j.val z) = besselTracePotential β (f j) z) →
          (∫⁻ x, ENNReal.ofReal (‖a x‖^2) ∂η) ≤
            C * ENNReal.ofReal K * ∑ j, ∫⁻ y, ENNReal.ofReal (‖f j y‖^2) := by
  classical
  obtain ⟨s, hs⟩ := bessel_trace_atlas_finite (F := F)
  have hLocal (j : s) := bessel_trace_local_chart (BesselTraceDisk j.val) (isCompact_closedBall _ _)
    (besselTraceAtlasMap j.val) (bessel_trace_atlas_embedding j.val) 2 (by norm_num)
    (fun z x => (bessel_trace_atlas_lipschitz j.val).dist_le_mul z x)
    n hn (bessel_trace_atlas_dimension j.val n hDim) hβ₀ hβ₁
  choose C hC hTrace using hLocal
  refine ⟨s, (Fintype.card s : ℝ≥0∞) * ∑ j, C j,
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.sum_ne_top.mpr (fun j _ => hC j)),
    hs, fun η K hK hη a f ha hf hRep => ?_⟩
  let u (j : s) (x : BesselTraceSphere F) := besselTraceAtlasWeight s j x * a x
  have hU (j : s) : Measurable (u j) :=
    (bessel_trace_atlas_weight_continuous s hs j).measurable.mul ha
  have hSum (x : BesselTraceSphere F) : (∑ j, u j x) = a x := by
    simp only [u, ← Finset.sum_mul, bessel_trace_atlas_weight_sum s hs x, one_mul]
  simp_rw [← hSum]
  refine bessel_trace_finite_sum η u hU (ENNReal.ofReal K) C _ (fun j => ?_)
  exact hTrace j η K hK hη (u j) (f j) (hU j) (hf j)
    (fun x hx => by simp only [u, bessel_trace_atlas_weight_zero s j x hx, zero_mul]) (hRep j)

end YauGap.Spectral
