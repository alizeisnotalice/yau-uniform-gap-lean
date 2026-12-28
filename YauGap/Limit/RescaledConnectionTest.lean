module

public import YauGap.Limit.RescaledConnection
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Connection corrections in the rescaled test identity -/

@[expose] public noncomputable section

namespace YauGap.Limit

open Filter MeasureTheory Set
open YauGap.Geometry
open scoped BigOperators InnerProductSpace

variable {n m : ℕ}

/-- The divergence of a constant coordinate vector field contributes
exactly the derivative of the coordinate volume density. -/
theorem chartDivergence_constant_frame {X : LocalModel n → LocalModel m} {x : LocalModel n}
    (hX : ContDiffAt ℝ 2 X x) (himm : Function.Injective (fderiv ℝ X x))
    (v : LocalModel n) :
    Area.jacobian X x * chartDivergence X (fun y => fderiv ℝ X y v) x =
      fderiv ℝ (Area.jacobian X) x v := by
  have h := chartDivergence_pushforward_eq hX
    (differentiableAt_const (𝕜 := ℝ) (c := v) (x := x)) himm
  have h0 : fderiv ℝ (fun _ : LocalModel n => v) x = 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) v x).fderiv
  have he :
      chartDivergence X (fun y => fderiv ℝ X y v) x =
        metricTrace (Area.chartGram X x) (fun i j =>
          ⟪localSecond X x v (coordinateVector i), fderiv ℝ X x (coordinateVector j)⟫_ℝ) := by
    simpa only [h0, zero_apply, PiLp.zero_apply,
      Finset.sum_const_zero, zero_add] using h
  rw [he, fderiv_chartJacobian_eq hX himm]

/-- An essentially bounded gradient paired with connection coefficients
uniformly approaching zero has a vanishing Christoffel correction in
the coordinate patch. -/
theorem chartConnection_contraction_eventually_small
    [MeasurableSpace (LocalModel n)] [BorelSpace (LocalModel n)]
    (dx : Measure (LocalModel n)) {K : Set (LocalModel n)} (hK : MeasurableSet K)
    {G : Fin n → ℕ → LocalModel n → ℝ}
    (hG : ∀ j, TendstoUniformlyOn (G j) (fun _ => 0) atTop K)
    {p : ℕ → LocalModel n → LocalModel n →L[ℝ] ℝ} {L : ℝ}
    (hp : ∀ᶠ i in atTop, ∀ᵐ x ∂(dx.restrict K), ‖p i x‖ ≤ L) :
    ∀ ε > 0, ∀ᶠ i in atTop, ∀ᵐ x ∂(dx.restrict K),
      ‖∑ j, G j i x * p i x (coordinateVector j)‖ ≤ ε := by
  intro ε hε
  let M := max L 1
  let N := (n : ℝ) + 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hN : 0 < N := by dsimp [N]; positivity
  have hδ : 0 < ε / (N * M) := div_pos hε (mul_pos hN hM)
  have hsmall := Filter.eventually_all.mpr fun j =>
    Metric.tendstoUniformlyOn_iff.mp (hG j) (ε / (N * M)) hδ
  filter_upwards [hsmall, hp] with i hi hi'
  filter_upwards [ae_restrict_mem hK, hi'] with x hx hpx
  calc
    _ ≤ ∑ j, ‖G j i x * p i x (coordinateVector j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, (ε / (N * M)) * M := by
      apply Finset.sum_le_sum
      intro j _
      have ha := hi j x hx
      rw [dist_zero_left] at ha
      have hb := (p i x).le_opNorm (coordinateVector j)
      have hn : ‖coordinateVector j‖ = 1 :=
        (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one j
      rw [hn, mul_one] at hb
      rw [norm_mul]
      exact mul_le_mul ha.le (hb.trans (hpx.trans (le_max_left _ _))) (norm_nonneg _) hδ.le
    _ ≤ N * ((ε / (N * M)) * M) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by dsimp [N]; linarith) (by positivity)
    _ = ε := by field_simp

end YauGap.Limit
