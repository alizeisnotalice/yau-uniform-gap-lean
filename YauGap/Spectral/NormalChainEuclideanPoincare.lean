module

public import YauGap.Poincare.Ball
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import YauGap.Poincare.Variance
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Normed.Operator.NormedSpace

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The genuine mean oscillation estimate on every Euclidean Hilbert
ball, obtained by the orthonormal coordinate isometry from the
existing Euclidean variance proof. -/
theorem normal_chain_euclidean_mean_bound (g : E → ℝ) (hg : ContDiff ℝ ∞ g)
    {r : ℝ} (hr : 0 < r) (m : ℕ) (hm : Module.finrank ℝ E = m) :
    Poincare.errorSq volume (ball 0 r) g (Poincare.center volume (ball 0 r) g) ≤
      4 * (2 : ℝ)^m * r^2 * ∫ y in ball (0 : E) r, ‖fderiv ℝ g y‖^2 := by
  let e : E ≃ₗᵢ[ℝ] YauGap.E m :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hm)).repr
  let G := g ∘ e.symm
  have hG : ContDiff ℝ ∞ G := hg.comp e.symm.toContinuousLinearEquiv.contDiff
  have hPres : MeasurePreserving e (volume : Measure E) volume := e.measurePreserving
  have hEmb := e.isometry.isClosedEmbedding.measurableEmbedding
  let B := ball (0 : E) r
  let U := ball (0 : YauGap.E m) r
  have hU : e '' B = U := by
    have h := e.toIsometryEquiv.image_ball (0 : E) r
    change e '' ball (0 : E) r = ball (e 0) r at h
    simpa only [B,U,map_zero] using h
  have hInt (h : YauGap.E m → ℝ) : (∫ y in U,h y) = ∫ x in B,h (e x) := by
    rw [← hU]
    exact hPres.setIntegral_image_emb hEmb h B
  have hEq : (∫ y in U,∫ z in U,(G y-G z)^2) = ∫ y in B,∫ z in B,(g y-g z)^2 := by
    rw [hInt]
    apply integral_congr_ae
    exact .of_forall fun y => by
      change (∫ z in U,(G (e y)-G z)^2) = _
      rw [hInt]
      simp only [G, Function.comp_apply, e.symm_apply_apply]
  have hVol : (volume : Measure (YauGap.E m)).real U = (volume : Measure E).real B := by
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using hInt (fun _ => (1:ℝ))
  have hGrad (x : E) : ‖fderiv ℝ G (e x)‖ ≤ ‖fderiv ℝ g x‖ := by
    have hd := hg.differentiable (by simp) (e.symm (e x))
    have H := hd.hasFDerivAt.comp (e x) e.symm.toContinuousLinearEquiv.hasFDerivAt
    change ‖fderiv ℝ G (e x)‖ ≤ _
    have hDer : fderiv ℝ G (e x) = (fderiv ℝ g x).comp (e.symm.toContinuousLinearEquiv : YauGap.E m →L[ℝ] E) := by
      simpa only [G, e.symm_apply_apply] using H.fderiv
    rw [hDer]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hN : ‖(e.symm.toContinuousLinearEquiv : YauGap.E m →L[ℝ] E)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => by
        change ‖e.symm y‖ ≤ 1*‖y‖
        rw [e.symm.norm_map, one_mul])
    exact mul_le_of_le_one_right (norm_nonneg _) hN
  have hE : (∫ y in U, ‖fderiv ℝ G y‖^2) ≤ ∫ y in B, ‖fderiv ℝ g y‖^2 := by
    rw [hInt]
    have hIc : IsCompact (closedBall (0 : E) r) := isCompact_closedBall _ _
    have h₁ := (((hG.continuous_fderiv (by simp)).comp e.continuous).norm.pow 2).continuousOn.integrableOn_compact (μ := (volume : Measure E)) hIc
    have h₂ := ((hg.continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact (μ := (volume : Measure E)) hIc
    exact integral_mono (h₁.mono_set ball_subset_closedBall) (h₂.mono_set ball_subset_closedBall)
      fun x => pow_le_pow_left₀ (norm_nonneg _) (hGrad x) 2
  have hBall := Poincare.ball_oscillation_le (x := (0 : YauGap.E m)) hr isOpen_univ (subset_univ _)
    G (hG.of_le (by simp)).contDiffOn
  change (∫ y in U,∫ z in U,(G y-G z)^2) ≤
    (4*(2:ℝ)^m*r^2*(volume : Measure (YauGap.E m)).real U)*(∫ y in U,‖fderiv ℝ G y‖^2) at hBall
  rw [hEq,hVol] at hBall
  let ν := (volume : Measure E).restrict B
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hν : 0 < ν.real univ := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  have hI : Integrable g ν := (hg.continuous.continuousOn.integrableOn_compact
    (isCompact_closedBall (0:E) r)).mono_set ball_subset_closedBall
  have hI2 : Integrable (fun x => (g x)^2) ν := ((hg.continuous.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall (0:E) r)).mono_set ball_subset_closedBall
  have H := Poincare.mass_mul_variance_le (S := (univ : Set E)) hI hI2 (by exact hν)
  rw [Poincare.errorSq,Poincare.center,setIntegral_univ,setIntegral_univ,
    measureReal_def, Measure.restrict_apply_univ, ← measureReal_def] at H
  simp_rw [setIntegral_univ] at H
  change (volume : Measure E).real B * Poincare.errorSq volume B g (Poincare.center volume B g) ≤ _ at H
  have hR : 0 < (volume : Measure E).real B := by
    exact ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  apply le_of_mul_le_mul_left _ hR
  exact H.trans (hBall.trans ((mul_le_mul_of_nonneg_left hE (by positivity :
    0 ≤ 4*(2:ℝ)^m*r^2*(volume : Measure E).real B)).trans_eq (by ring)))

end YauGap.Spectral
