module

public import YauGap.Spectral.BesselTraceVolume
public import YauGap.Spectral.BesselTraceSphereJet

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal MeasureTheory InnerProductSpace Topology

namespace YauGap.Spectral

open YauGap.Harmonic

variable {n : ℕ}

/-- The graph of a tangent disk fits between its original spherical cap
and the doubled cap. The integral estimates are for the actual
Hausdorff volume, not an approximate chart density. -/
theorem normal_chain_cap_chart_integrals (x : E (n+2)) (hx : ‖x‖ = 1)
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1/2) (f : E (n+2) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y in ball x r, f y ∂sphereVolume n) ≤
      (2 : ℝ≥0∞)^(n+1) * (∫⁻ v in ball (0 : ((ℝ ∙ x)ᗮ : Submodule ℝ (E (n+2)))) r,
        f (Sampling.sphereVolumeChart x v)) ∧
    (∫⁻ v in ball (0 : ((ℝ ∙ x)ᗮ : Submodule ℝ (E (n+2)))) r,
      f (Sampling.sphereVolumeChart x v)) ≤
      ∫⁻ y in ball x (2*r), f y ∂sphereVolume n := by
  let T := ((ℝ ∙ x)ᗮ : Submodule ℝ (E (n+2)))
  let ψ := Sampling.sphereVolumeChart x
  let B := ball (0 : T) r
  let ν := Sampling.sphereChartPullback x (n+1)
  have hDim : Module.finrank ℝ T = n+1 :=
    bessel_trace_atlas_dimension (F := E (n+2)) ⟨x, by simpa only [mem_sphere, dist_zero_right] using hx⟩
      n (by simp [E, Nat.add_assoc])
  have hCmp := Sampling.sphereChartPullback_restrict_comparison x hx (n+1) hr₁
  have hVol : (μHE[n+1] : Measure T) = volume := by
    rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hDim]
  change (μHE[n+1] : Measure T).restrict B ≤ ν.restrict B ∧
    ν.restrict B ≤ ((2 : ℝ≥0∞)^(n+1)) • (μHE[n+1] : Measure T).restrict B at hCmp
  rw [hVol] at hCmp
  -- Use only the two comparisons on the chart domain.
  have hCap : sphere (0 : E (n+2)) 1 ∩ ball x r ⊆ ψ '' B :=
    (Sampling.sphereVolumeChart_ball_sandwich x hx hr hr₁).2
  have hBig : ψ '' B ⊆ sphere (0 : E (n+2)) 1 ∩ ball x (2*r) := by
    rintro _ ⟨v,hv,rfl⟩
    have hvN : ‖v‖ < r := by simpa only [B, mem_ball, dist_zero_right] using hv
    refine ⟨?_, ?_⟩
    · rw [mem_sphere, dist_zero_right]
      exact Sampling.norm_sphereVolumeChart_eq_one x hx v (hvN.le.trans (by linarith))
    · have hL := (Sampling.lipschitzOnWith_sphereVolumeChart x hx).dist_le_mul v
        (ball_subset_ball hr₁ hv) 0 (mem_ball_self (by norm_num))
      rw [Sampling.sphereVolumeChart_zero, dist_zero_right] at hL
      refine hL.trans_lt ?_
      exact mul_lt_mul_of_pos_left hvN (by norm_num)
  have hMeasure (s : ℝ) : (sphereVolume n).restrict (ball x s) =
      (μHE[n+1] : Measure (E (n+2))).restrict (sphere 0 1 ∩ ball x s) := by
    rw [bessel_trace_sphere_volume_eq, Measure.restrict_restrict measurableSet_ball, inter_comm]
  have hF : Measurable (fun v : T => f (ψ v)) :=
    hf.comp (Sampling.measurableEmbedding_sphereVolumeChart x).measurable
  constructor
  · rw [hMeasure]
    calc
      _ ≤ ∫⁻ y in ψ '' B, f y ∂(μHE[n+1] : Measure (E (n+2))) := lintegral_mono_set hCap
      _ = ∫⁻ v in B, f (ψ v) ∂ν :=
        (Sampling.setLIntegral_sphereChartPullback_eq_image x (n+1) B f hf).symm
      _ ≤ _ := by
        refine (lintegral_mono' hCmp.2 le_rfl).trans_eq ?_
        rw [lintegral_smul_measure, smul_eq_mul]
  · rw [hMeasure]
    calc
      _ ≤ ∫⁻ v in B, f (ψ v) ∂ν := lintegral_mono' hCmp.1 le_rfl
      _ = ∫⁻ y in ψ '' B, f y ∂(μHE[n+1] : Measure (E (n+2))) :=
        Sampling.setLIntegral_sphereChartPullback_eq_image x (n+1) B f hf
      _ ≤ _ := lintegral_mono_set hBig

/-- Uniform volume of actual spherical balls, expressed in real
mass so it can be used directly in the mean-oscillation recurrence. -/
theorem normal_chain_sphere_ball_volume (n : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (x : E (n+2)), ‖x‖ = 1 →
      ∀ r : ℝ, 0 < r → r ≤ 1/2 →
        c*r^(n+1) ≤ (sphereVolume n).real (ball x r) ∧
          (sphereVolume n).real (ball x r) ≤ C*r^(n+1) := by
  let A := Sampling.volumeChartUnitBall (n+1)
  have hA : 0 < A := Sampling.volumeChartUnitBall_pos _
  have hAf : A ≠ ⊤ := (Sampling.volumeChartUnitBall_lt_top _).ne
  let c := A.toReal / (2 : ℝ)^(n+1)
  let C := (2 : ℝ)^(n+1)*A.toReal
  refine ⟨c,C,by dsimp only [c]; exact div_pos (ENNReal.toReal_pos hA.ne' hAf) (by positivity),
    by dsimp only [C]; exact mul_pos (by positivity) (ENNReal.toReal_pos hA.ne' hAf),
    fun x hx r hr hr₁ => ?_⟩
  have hDim : Module.finrank ℝ (E (n+2)) = n+1+1 := by simp [E, Nat.add_assoc]
  have H := Sampling.euclideanHausdorff_sphere_cap_growth x hx (n+1) hDim hr hr₁
  let : IsFiniteMeasure (sphereVolume n) := finite_sphereVolume n
  have hMeas : sphereVolume n (ball x r) =
      (μHE[n+1] : Measure (E (n+2))) (sphere 0 1 ∩ ball x r) := by
    rw [bessel_trace_sphere_volume_eq, Measure.restrict_apply measurableSet_ball, inter_comm]
  rw [← hMeas] at H
  have h₁ := ENNReal.toReal_mono (measure_ne_top (sphereVolume n) _) H.1
  have h₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) hAf) ENNReal.ofReal_ne_top) H.2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (by positivity) _), div_pow] at h₁
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _),
    ENNReal.toReal_pow, ENNReal.toReal_ofNat] at h₂
  exact ⟨(by dsimp only [c]; rw [div_mul_eq_mul_div, mul_div_assoc]; exact h₁), h₂⟩

end YauGap.Spectral
