module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory Metric Set
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Tonelli reverses the incidence relation between centers and points in
their closed balls. The outer measure stays restricted to the set of
centers, so unmatched points contribute zero after reversal. -/
theorem setLIntegral_closedBall_swap
    (ν μ : Measure X) [SFinite ν] [SFinite μ] (S : Set X) (R : ℝ)
    (g : X → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in S, (∫⁻ y in closedBall x R, g y ∂μ) ∂ν) =
      ∫⁻ y, (ν.restrict S) (closedBall y R) * g y ∂μ := by
  classical
  let U : Set (X × X) := {p | dist p.2 p.1 ≤ R}
  let F (x y : X) := U.indicator (fun p => g p.2) (x, y)
  have hU : MeasurableSet U := measurableSet_le
    (measurable_snd.dist measurable_fst) measurable_const
  have hF : Measurable (Function.uncurry F) := (hg.comp measurable_snd).indicator hU
  have hx (x : X) : F x = (closedBall x R).indicator g := by
    ext y
    simp only [F, U, indicator_apply, mem_ofPred_eq, mem_closedBall]
  have hy (y : X) : (fun x => F x y) = (closedBall y R).indicator (fun _ => g y) := by
    ext x
    simp only [F, U, indicator_apply, mem_ofPred_eq, mem_closedBall, dist_comm y x]
  calc
    (∫⁻ x in S, (∫⁻ y in closedBall x R, g y ∂μ) ∂ν) =
        ∫⁻ x in S, (∫⁻ y, F x y ∂μ) ∂ν := by
      simp_rw [hx, lintegral_indicator measurableSet_closedBall]
    _ = ∫⁻ y, (∫⁻ x in S, F x y ∂ν) ∂μ := lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ y, (ν.restrict S) (closedBall y R) * g y ∂μ := by
      simp_rw [hy, lintegral_indicator_const measurableSet_closedBall, mul_comm]

/-- The Fubini estimate used at each fixed radius and shell. If the
incidences localize to `U`, the bound retains that localization. -/
theorem setLIntegral_closedBall_le_of_localization
    (ν μ : Measure X) [SFinite ν] [SFinite μ] (S U : Set X) (hU : MeasurableSet U)
    (R : ℝ) (M : ℝ≥0∞) (g : X → ℝ≥0∞) (hg : Measurable g)
    (hvol : ∀ y, ν (closedBall y R) ≤ M)
    (hlocal : ∀ x ∈ S, ∀ y ∈ closedBall x R, y ∈ U) :
    (∫⁻ x in S, (∫⁻ y in closedBall x R, g y ∂μ) ∂ν) ≤
      M * (∫⁻ y in U, g y ∂μ) := by
  rw [setLIntegral_closedBall_swap ν μ S R g hg, ← lintegral_const_mul M hg]
  rw [← lintegral_indicator hU]
  apply lintegral_mono
  intro y
  change (ν.restrict S) (closedBall y R) * g y ≤ U.indicator (fun a => M * g a) y
  by_cases hy : y ∈ U
  · rw [indicator_of_mem hy]
    gcongr
    exact (Measure.restrict_le_self (s := S) (μ := ν) (closedBall y R)).trans (hvol y)
  · have hempty : closedBall y R ∩ S = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      rintro x ⟨hxy, hx⟩
      apply hy (hlocal x hx y ?_)
      simpa [mem_closedBall, dist_comm] using hxy
    rw [Measure.restrict_apply measurableSet_closedBall, hempty, measure_empty, zero_mul,
      indicator_of_notMem hy]

/-- Add a center-dependent cost to the localized Fubini estimate. Only its
upper bound on the actual set of centers is used. -/
theorem setLIntegral_weighted_closedBall_le_of_localization
    (ν μ : Measure X) [SFinite ν] [SFinite μ] (S U : Set X)
    (hS : MeasurableSet S) (hU : MeasurableSet U) (R : ℝ) (M c : ℝ≥0∞)
    (g w : X → ℝ≥0∞) (hg : Measurable g) (hw : ∀ x ∈ S, w x ≤ c)
    (hvol : ∀ y, ν (closedBall y R) ≤ M)
    (hlocal : ∀ x ∈ S, ∀ y ∈ closedBall x R, y ∈ U) :
    (∫⁻ x in S, w x * (∫⁻ y in closedBall x R, g y ∂μ) ∂ν) ≤
      (c * M) * (∫⁻ y in U, g y ∂μ) := by
  calc
    (∫⁻ x in S, w x * (∫⁻ y in closedBall x R, g y ∂μ) ∂ν) ≤
        ∫⁻ x in S, c * (∫⁻ y in closedBall x R, g y ∂μ) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS] with x hx
      gcongr
      exact hw x hx
    _ = c * (∫⁻ x in S, (∫⁻ y in closedBall x R, g y ∂μ) ∂ν) := by
      have hm : Measurable (fun x : X => ∫⁻ y in closedBall x R, g y ∂μ) := by
        let U' : Set (X × X) := {p | dist p.2 p.1 ≤ R}
        have hU' : MeasurableSet U' := measurableSet_le
          (measurable_snd.dist measurable_fst) measurable_const
        have hF : Measurable (U'.indicator (fun p => g p.2)) :=
          (hg.comp measurable_snd).indicator hU'
        convert hF.lintegral_prod_right' (ν := μ) using 1
        funext x
        rw [← lintegral_indicator measurableSet_closedBall]
        apply lintegral_congr
        intro y
        classical
        simp only [U', indicator_apply, mem_ofPred_eq, mem_closedBall]
      exact lintegral_const_mul c hm
    _ ≤ c * (M * (∫⁻ y in U, g y ∂μ)) :=
      by
        gcongr
        exact setLIntegral_closedBall_le_of_localization ν μ S U hU R M g hg hvol hlocal
    _ = (c * M) * (∫⁻ y in U, g y ∂μ) := by rw [mul_assoc]

/-- The scalar factor after Fubini: the powers of the spatial radius and
the normalization `σ` cancel exactly. -/
theorem volume_shell_cost_cancellation (n k : ℕ) {r σ a : ℝ}
    (hr : 0 < r) (hσ : 0 < σ) (ha : 0 < a) (hn : 0 < n) (V : ℝ) :
    (σ / (r ^ 2 * ((2 : ℝ) ^ k * (a * σ * r ^ (n - 1))))) * (V * r ^ (n + 1)) =
      ((1 / 2 : ℝ) ^ k) * (V / a) := by
  have hnk : n - 1 + 2 = n + 1 := by omega
  have hpow : r ^ (n + 1) = r ^ (n - 1) * r ^ (2 : ℕ) := by
    rw [← hnk, pow_add]
  rw [hpow, div_pow, one_pow]
  field_simp [hr.ne', hσ.ne', ha.ne']

end YauGap.Sampling
