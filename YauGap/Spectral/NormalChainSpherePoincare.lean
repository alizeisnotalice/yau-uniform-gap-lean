module

public import YauGap.Spectral.NormalChainSphereBallChart
public import YauGap.Spectral.NormalChainEuclideanPoincare

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal MeasureTheory InnerProductSpace Topology

namespace YauGap.Spectral

open YauGap.Harmonic YauGap.Geometry

variable {n : ℕ}

set_option maxHeartbeats 1200000 in
/-- Dimension-only local Poincaré estimate on the actual round
sphere, with gradient evaluated on the doubled spherical cap.
It follows from the true chart measure comparisons and Euclidean
variance, and is valid at every center and every positive small radius. -/
theorem normal_chain_sphere_poincare_smooth (n : ℕ)
    (x : E (n+2)) (hx : ‖x‖ = 1) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1/2)
    (f : E (n+2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    Poincare.errorSq (sphereVolume n) (ball x r) f
      (Poincare.center (sphereVolume n) (ball x r) f) ≤
        (16*(2:ℝ)^(2*(n+1)))*r^2 *
          ∫ y in ball x (2*r), ‖roundGradient f y‖^2 ∂sphereVolume n := by
  let μ := sphereVolume n
  let : IsFiniteMeasure μ := finite_sphereVolume n
  let T := ((ℝ ∙ x)ᗮ : Submodule ℝ (E (n+2)))
  let B := ball (0 : T) r
  let ψ := Sampling.sphereVolumeChart x
  let ψs := Sampling.sphereVolumeSmoothChart x
  let g := f ∘ ψs
  have hg : ContDiff ℝ ∞ g := hf.comp (Sampling.contDiff_sphereVolumeSmoothChart x)
  let a := Poincare.center volume B g
  have hDim : Module.finrank ℝ T = n+1 := bessel_trace_atlas_dimension
    (F := E (n+2)) ⟨x,by simpa only [mem_sphere,dist_zero_right] using hx⟩ n (by simp [E,Nat.add_assoc])
  have hM : 0 < μ.real (ball x r) := by
    obtain ⟨c,C,hc,hC,hVol⟩ := normal_chain_sphere_ball_volume n
    exact (mul_pos hc (pow_pos hr _)).trans_le (hVol x hx r hr hr₁).1
  have hI := integrable_sphereVolume_of_continuous hf.continuous
  have hI₂ := integrable_sphereVolume_of_continuous (hf.continuous.pow 2)
  have hOpt := Poincare.errorSq_center_le hI hI₂ hM a
  have hCap : Poincare.errorSq μ (ball x r) f a ≤ (2:ℝ)^(n+1)*Poincare.errorSq volume B g a := by
    let F (y : E (n+2)) := ENNReal.ofReal ((f y-a)^2)
    have hF : Measurable F := ((hf.continuous.sub continuous_const).pow 2).measurable.ennreal_ofReal
    have H := (normal_chain_cap_chart_integrals x hx hr hr₁ F hF).1
    have hEq : (∫⁻ v in B, F (ψ v)) = ∫⁻ v in B, ENNReal.ofReal ((g v-a)^2) := by
      apply lintegral_congr_ae
      refine (ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ fun v hv => ?_)
      change ENNReal.ofReal ((f (ψ v)-a)^2) = ENNReal.ofReal ((f (ψs v)-a)^2)
      dsimp only [ψ, ψs]
      rw [Sampling.sphereVolumeSmoothChart_eq x v (ball_subset_closedBall (ball_subset_ball hr₁ hv))]
    change (∫⁻ y in ball x r,F y ∂μ) ≤ (2:ℝ≥0∞)^(n+1)*∫⁻ v in B,F (ψ v) at H
    rw [hEq, ← ofReal_integral_eq_lintegral_ofReal
      ((Poincare.integrable_error hI hI₂ a).restrict) (ae_of_all _ fun _ => sq_nonneg _)] at H
    have hgi : Integrable (fun v => (g v-a)^2) ((volume : Measure T).restrict B) :=
      (((hg.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun _ => sq_nonneg _),
      ] at H
    have hc2 : ENNReal.ofReal ((2:ℝ)^(n+1)) = (2:ℝ≥0∞)^(n+1) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [← hc2, ← ENNReal.ofReal_mul (pow_nonneg (by norm_num) _)] at H
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg (by norm_num) _)
      (integral_nonneg fun _ => sq_nonneg _))).mp H
  have hEg := normal_chain_euclidean_mean_bound g hg hr (n+1) hDim
  have hGrad : (∫ z in B, ‖fderiv ℝ g z‖^2) ≤
      4 * ∫ y in ball x (2*r), ‖roundGradient f y‖^2 ∂μ := by
    have hF : Measurable (fun y => ENNReal.ofReal (‖roundGradient f y‖^2)) :=
      ((continuous_roundGradient (hf.of_le (by simp))).norm.pow 2).measurable.ennreal_ofReal
    have H := (normal_chain_cap_chart_integrals x hx hr hr₁ _ hF).2
    have hPoint (z : T) (hz : z ∈ B) :
        ENNReal.ofReal (‖fderiv ℝ g z‖^2) ≤
          4 * ENNReal.ofReal (‖roundGradient f (ψ z)‖^2) := by
      have h := Sampling.norm_fderiv_sphereVolumeSmoothChart_comp_le f (hf.of_le (by simp))
        x hx z (ball_subset_ball hr₁ hz)
      change ‖fderiv ℝ g z‖ ≤ 2*‖roundGradient f (ψ z)‖ at h
      have h0 : 0 ≤ ‖fderiv ℝ g z‖ := norm_nonneg (fderiv ℝ g z)
      have hSq : ‖fderiv ℝ g z‖^2 ≤ (2*‖roundGradient f (ψ z)‖)^2 :=
        pow_le_pow_left₀ h0 h 2
      have hFour : (2*‖roundGradient f (ψ z)‖)^2 = 4*‖roundGradient f (ψ z)‖^2 := by ring
      calc
        _ ≤ ENNReal.ofReal (4*‖roundGradient f (ψ z)‖^2) :=
          ENNReal.ofReal_le_ofReal (hSq.trans_eq hFour)
        _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    have hG : Measurable (fun z : T => ENNReal.ofReal (‖roundGradient f (ψ z)‖^2)) :=
      hF.comp (Sampling.measurableEmbedding_sphereVolumeChart x).measurable
    have H' : (∫⁻ z in B, ENNReal.ofReal (‖fderiv ℝ g z‖^2)) ≤
        4*(∫⁻ y in ball x (2*r), ENNReal.ofReal (‖roundGradient f y‖^2) ∂μ) := by
      calc
        _ ≤ ∫⁻ z in B, 4*ENNReal.ofReal (‖roundGradient f (ψ z)‖^2) :=
          lintegral_mono_ae ((ae_restrict_iff' measurableSet_ball).mpr (ae_of_all _ hPoint))
        _ = 4*(∫⁻ z in B, ENNReal.ofReal (‖roundGradient f (ψ z)‖^2)) := lintegral_const_mul _ hG
        _ ≤ _ := mul_le_mul_right H _
    have hgi : Integrable (fun z => ‖fderiv ℝ g z‖^2) ((volume : Measure T).restrict B) :=
      (((hg.continuous_fderiv (by simp)).norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have hfi : Integrable (fun y => ‖roundGradient f y‖^2) μ :=
      integrable_sphereVolume_of_continuous ((continuous_roundGradient (hf.of_le (by simp))).norm.pow 2)
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hfi.restrict (ae_of_all _ fun _ => sq_nonneg _)] at H'
    have hc4 : ENNReal.ofReal (4*(∫ y in ball x (2*r), ‖roundGradient f y‖^2 ∂μ)) =
      4 * ENNReal.ofReal (∫ y in ball x (2*r), ‖roundGradient f y‖^2 ∂μ) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    rw [← hc4] at H'
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))).mp H'
  refine hOpt.trans (hCap.trans ?_)
  refine (mul_le_mul_of_nonneg_left hEg (pow_nonneg (by norm_num) _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGrad (by positivity :
    0 ≤ 4*(2:ℝ)^(n+1)*r^2)) (pow_nonneg (by norm_num) _)).trans_eq ?_
  rw [show 2*(n+1) = (n+1)*2 by omega, pow_mul]
  change _ = _ * (∫ y in ball x (2*r), ‖roundGradient f y‖^2 ∂μ)
  ring

end YauGap.Spectral
