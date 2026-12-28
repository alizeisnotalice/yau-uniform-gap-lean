module

public import YauGap.Equator
public import YauGap.Rayleigh
public import YauGap.Sampling.DensityRadius
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Representatives in the local absorption estimate

The submean argument in Lemma 4.3 evaluates the subharmonic representative
at the center of a ball. This file records why a statement only about the
distribution represented by a bounded measurable function cannot give a
bound on its assigned value at one point. The example uses an actual smooth
minimal equator and positive density radii that can be arbitrarily small. -/

@[expose] public noncomputable section

namespace YauGap.Absorption

open Filter MeasureTheory Set Metric NormedSpace
open scoped Topology ENNReal MeasureTheory

variable {n : ℕ}

/-- The spherical volume in the ambient space. -/
def sphereMeasure (n : ℕ) : Measure (E (n + 2)) :=
  (μHE[n + 1] : Measure (E (n + 2))).restrict {x | ‖x‖ = 1}

theorem euclideanHausdorff_singleton {d : ℕ} (hd : 0 < d) (x : E (n + 2)) :
    (μHE[d] : Measure (E (n + 2))) {x} = 0 := by
  let : NullSingletonClass (μH[d] : Measure (E (n + 2))) :=
    Measure.nullSingletonClass_hausdorff _ (by exact_mod_cast hd : (0 : ℝ) < d)
  rw [Measure.euclideanHausdorffMeasure_def, smul_apply, measure_singleton, smul_zero]

theorem surfaceMeasure_singleton (hn : 0 < n) (M : Set (E (n + 2))) (x : E (n + 2)) :
    surfaceMeasure M {x} = 0 :=
  (Measure.restrict_le_self {x}).trans_eq (euclideanHausdorff_singleton hn x) |>.antisymm bot_le

theorem sphereMeasure_singleton (x : E (n + 2)) : sphereMeasure n {x} = 0 :=
  (Measure.restrict_le_self {x}).trans_eq
    (euclideanHausdorff_singleton (Nat.succ_pos n) x) |>.antisymm bot_le

/-- A normalized perturbation in the first coordinate leaves the equator. -/
theorem off_equator_near {p : E (n + 2)} (hp : p ∈ equator n) {r : ℝ} (hr : 0 < r) :
    ∃ x : E (n + 2), ‖x‖ = 1 ∧ x ∉ equator n ∧ p ∈ ball x r := by
  obtain ⟨hp0, hpn⟩ := (mem_equator_iff p).mp hp
  let b := EuclideanSpace.basisFun (Fin (n + 2)) ℝ 0
  let z (t : ℝ) := p + t • b
  have hz : Continuous z := continuous_const.add (continuous_id.smul continuous_const)
  have hz0 : z 0 = p := by simp [z]
  have hz0' : ‖z 0‖ ≠ 0 := by rw [hz0, hpn]; exact one_ne_zero
  have hw : ContinuousAt (fun t => normalize (z t)) 0 :=
    (hz.continuousAt.norm.inv₀ hz0').smul hz.continuousAt
  have h0 : normalize (z 0) ∈ ball p r := by
    rw [hz0, normalize_eq_self_of_norm_eq_one hpn]
    exact mem_ball_self hr
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), normalize (z t) ∈ ball p r :=
    (hw.eventually (isOpen_ball.mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  have hgt : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hball⟩ := (hgt.and hnear).exists
  have ht0 : t ≠ 0 := (show 0 < t from ht).ne'
  have hc : z t 0 = t := by
    simp [z, b, hp0, EuclideanSpace.basisFun_apply]
  have hzt : z t ≠ 0 := by
    intro h
    apply ht0
    rw [← hc, h]
    rfl
  refine ⟨normalize (z t), norm_normalize hzt, ?_, mem_ball_comm.mp hball⟩
  intro h
  have hh := ((mem_equator_iff _).mp h).1
  change ‖z t‖⁻¹ * z t 0 = 0 at hh
  rw [hc] at hh
  exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hzt)) ht0 hh


open Sampling

/-- A point off the equator has a positive radius, and varying the threshold
scale realizes radii below any prescribed positive number. -/
theorem small_positive_radius (hn : 0 < n) {d₀ ε : ℝ} (hd : 0 < d₀) (hε : 0 < ε) :
    ∃ (x : E (n + 2)) (σ : ℝ), ‖x‖ = 1 ∧ x ∉ equator n ∧ 0 < σ ∧
      0 < densityRadius (surfaceMeasure (equator n)) n σ d₀ x ∧
      densityRadius (surfaceMeasure (equator n)) n σ d₀ x < ε := by
  have hM := hypersurface_equator n hn
  let μ := surfaceMeasure (equator n)
  let : IsFiniteMeasure μ := surfaceMeasure_finite hM.1 hM.2.2.2.1
  obtain ⟨p, hp⟩ := hM.2.1.nonempty
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  obtain ⟨x, hx, hxM, hxp⟩ := off_equator_near hp hr
  have hpos : 0 < μ (closedBall x r) :=
    (surfaceMeasure_pos_of_mem_open hM.2.2.2.1 isOpen_ball hp hxp).trans_le
      (measure_mono ball_subset_closedBall)
  let σ := (μ (closedBall x r)).toReal / r ^ (n - 1)
  have hσ : 0 < σ := div_pos (ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)) (pow_pos hr _)
  have hcrit : r ∈ criticalRadii μ n σ x := by
    refine ⟨hr, ?_⟩
    unfold σ
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hr.ne'), ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine ⟨x, σ, hx, hxM, hσ, ?_, (densityRadius_le_of_critical hd.le hcrit).trans_lt
    (half_lt_self hε)⟩
  obtain ⟨δ, hδ, hsub⟩ :=
    Metric.mem_nhds_iff.mp (hM.1.isClosed.isOpen_compl.mem_nhds hxM)
  refine (lt_min hd hδ).trans_le (le_densityRadius_of_subcritical (min_le_left _ _) ?_)
  intro s hs hs'
  have hdisj : closedBall x s ∩ equator n = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    have hlt := (mem_closedBall.mp hy.1).trans_lt (lt_min_iff.mp hs').2
    exact hsub (mem_ball.mpr hlt) hy.2
  rw [surfaceMeasure, Measure.restrict_apply isClosed_closedBall.measurableSet,
    hdisj, measure_empty]
  exact ENNReal.ofReal_pos.mpr (mul_pos hσ (pow_pos hs _))

/-- The function supported at the center is zero in both measure spaces.
The two tests can be arbitrary, including a compactly supported test and
its spherical Laplacian. -/
theorem point_change (hn : 0 < n) (x : E (n + 2)) (γ σ : ℝ) :
    ∃ Z : E (n + 2) → ℝ, Measurable Z ∧ (∀ y, Z y ∈ Icc (0 : ℝ) 1) ∧ Z x = 1 ∧
      ∀ (φ lapφ : E (n + 2) → ℝ), (∫ y, Z y * lapφ y ∂sphereMeasure n) =
        γ / σ * ∫ y, Z y * φ y ∂surfaceMeasure (equator n) := by
  let Z : E (n + 2) → ℝ := ({x} : Set (E (n + 2))).indicator 1
  refine ⟨Z, measurable_const.indicator (measurableSet_singleton x), ?_, by simp [Z], ?_⟩
  · intro y
    by_cases h : y = x <;> simp [Z, h]
  · have hzero (η : Measure (E (n + 2))) (hz : η {x} = 0) (f : E (n + 2) → ℝ) :
        (∫ y, Z y * f y ∂η) = 0 := by
      rw [← integral_zero (μ := η) (G := ℝ)]
      apply integral_congr_ae
      filter_upwards [ae_iff.mpr (show η {y | ¬ y ≠ x} = 0 by simpa using hz)] with y hy
      simp [Z, hy]
    intro φ lapφ
    rw [hzero _ (sphereMeasure_singleton x), hzero _ (surfaceMeasure_singleton hn _ x), mul_zero]


/-- A pointwise estimate with a bounded measurable representative and only a
distributional equation fails at arbitrarily small positive density radii.
In particular the test identity holds when lapφ is the spherical Laplacian
of a smooth test supported in the ball of radius R times the density radius. -/
theorem representative_obstruction (hn : 2 ≤ n) {γ δ d₀ ε R : ℝ}
    (hδ : δ ≤ 1) (hd : 0 < d₀) (hε : 0 < ε) :
    ∃ (x : E (n + 2)) (σ : ℝ) (Z : E (n + 2) → ℝ),
      let d := densityRadius (surfaceMeasure (equator n)) n σ d₀ x
      Hypersurface (equator n) ∧ ‖x‖ = 1 ∧ 0 < σ ∧ 0 < d ∧ d < ε ∧
      Measurable Z ∧ (∀ y, Z y ∈ Icc (0 : ℝ) 1) ∧
      (∀ φ lapφ : E (n + 2) → ℝ, tsupport φ ⊆ ball x (R * d) →
        (∫ y, Z y * lapφ y ∂sphereMeasure n) =
          γ / σ * ∫ y, Z y * φ y ∂surfaceMeasure (equator n)) ∧ δ ≤ Z x := by
  have hn' : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) hn
  obtain ⟨x, σ, hx, _, hσ, hpos, hsmall⟩ := small_positive_radius hn' hd hε
  obtain ⟨Z, hm, hb, hval, heq⟩ := point_change hn' x γ σ
  exact ⟨x, σ, Z, hypersurface_equator n hn', hx, hσ, hpos, hsmall, hm, hb,
    fun φ lapφ _ => heq φ lapφ, hδ.trans_eq hval.symm⟩

section Submean

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The local submean bound singles out the representative used for point
evaluation in the absorption proof. -/
def SubmeanAt (ν : Measure X) (Z : X → ℝ) (x : X) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ),
    Z x * ν.real (ball x r) ≤ ∫ y in ball x r, Z y ∂ν

theorem SubmeanAt.le_of_ae_le {ν : Measure X} {Z : X → ℝ} {x : X} {b : ℝ}
    (hZ : SubmeanAt ν Z x)
    (hm : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < ν (ball x r) ∧ ν (ball x r) ≠ ⊤)
    (hi : ∀ᶠ r in 𝓝[>] (0 : ℝ), IntegrableOn Z (ball x r) ν)
    (hb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᵐ y ∂ν.restrict (ball x r), Z y ≤ b) :
    Z x ≤ b := by
  obtain ⟨r, hsub, ⟨hp, hfin⟩, hint, hle⟩ :=
    (Filter.Eventually.and hZ (hm.and (hi.and hb))).exists
  let : IsFiniteMeasure (ν.restrict (ball x r)) := isFiniteMeasure_restrict.mpr hfin
  have hupper := integral_mono_ae hint (integrable_const b) hle
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm] at hupper
  exact le_of_mul_le_mul_right (hsub.trans hupper) (ENNReal.toReal_pos hp.ne' hfin)

end Submean

end YauGap.Absorption
