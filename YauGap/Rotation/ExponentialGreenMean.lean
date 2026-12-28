module

public import YauGap.Rotation.ExponentialRadialProbability

@[expose] public section

open Filter MeasureTheory MeasureTheory.Measure Metric Set Real
open scoped ENNReal InnerProductSpace

namespace YauGap.Rotation

noncomputable section

/-- Only the interior portion is singular at the pole, so the compact radial
kernel is measurable on the entire distance axis. -/
theorem measurable_radialCompactGreen (n : ℕ) {ω t : ℝ} {k : ℝ → ℝ}
    (hω : 0 < ω) (htπ : t ≤ π / 2)
    (hk : IntegrableOn (fun a ↦ k a * (ω * Real.sin a ^ n)) (Icc 0 t)) :
    Measurable (radialCompactGreen n ω t k) := by
  let G := radialCompactGreen n ω t k
  have hGc : ContinuousOn G (Ioo 0 t) := by
    intro a ha
    exact (radialCompactGreen_hasDerivAt n hω htπ ha.1 ha.2 hk).continuousAt.continuousWithinAt
  have hG : G = (Ioo (0 : ℝ) t).piecewise G (fun _ ↦ 0) := by
    funext a
    by_cases ha : a ∈ Ioo 0 t
    · exact (piecewise_eq_of_mem _ _ _ ha).symm
    · change ¬ (0 < a ∧ a < t) at ha
      simp [radialCompactGreen, G, Set.piecewise, ha]
  change Measurable G
  rw [hG]
  exact hGc.measurable_piecewise continuousOn_const measurableSet_Ioo

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

/-- Exact radial change of variables gives an actual spherical `L¹` estimate
for the compact Green kernel. The mean-subtraction constant is consequently of
size `t²` in the same volume normalization. -/
theorem sphericalCompactGreen_mean_bound (n : ℕ) (hn : 2 ≤ n)
    (b : OrthonormalBasis (Fin (n + 2)) ℝ F) (y : sphere (0 : F) 1)
    {k : ℝ → ℝ} {t C : ℝ} (hC : 0 ≤ C) (ht : 0 < t) (htπ : t ≤ π / 2)
    (hkint : IntegrableOn (fun a ↦ k a * (sphericalRadialAreaRatio F n * Real.sin a ^ n)) (Icc 0 t))
    (hk : ∀ a ∈ Icc 0 t, 0 ≤ k a ∧ k a ≤ C / t ^ (n + 1) * edgeWeight n (a / t)) :
    let ω := sphericalRadialAreaRatio F n
    let K := radialCompactGreen n ω t k
    let G := fun x : sphere (0 : F) 1 ↦ K (sphericalRotationDistance y x)
    Integrable G (sphericalProbability F) ∧
      0 ≤ (∫ x, G x ∂sphericalProbability F) ∧
      (∫ x, G x ∂sphericalProbability F) ≤
        (ω * C * (π / 2) ^ n / ((n : ℝ) - 1)) * (t ^ 2 / 2) := by
  let ω := sphericalRadialAreaRatio F n
  let K := radialCompactGreen n ω t k
  let G := fun x : sphere (0 : F) 1 ↦ K (sphericalRotationDistance y x)
  let D := (ω * C * (π / 2) ^ n / ((n : ℝ) - 1)) * (t ^ 2 / 2)
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast Nat.lt_of_succ_le hn
  have hω : 0 < ω := sphericalRadialAreaRatio_pos n
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have htm : t < π := htπ.trans_lt (by linarith [pi_pos])
  have hK : Measurable K := measurable_radialCompactGreen n hω htπ hkint
  have hKm : Measurable (fun a ↦ ENNReal.ofReal (K a)) := hK.ennreal_ofReal
  have hK₀ (a : ℝ) : 0 ≤ K a := by
    by_cases ha : a ∈ Ioo 0 t
    · exact (radialCompactGreen_size_and_deriv n hn hω hC htπ ha.1 ha.2 hkint hk).1
    · simp [K, radialCompactGreen, show ¬ (0 < a ∧ a < t) from ha]
  have hM : Measurable G :=
    hK.comp ((Real.continuous_arccos.comp (continuous_const.inner continuous_subtypeVal)).measurable)
  let f := fun a : ℝ ↦ ENNReal.ofReal (Real.sin a ^ n) * ENNReal.ofReal (K a)
  have hf : Measurable f := (Real.continuous_sin.pow n).measurable.ennreal_ofReal.mul hKm
  have hEq : (∫⁻ x, ENNReal.ofReal (G x) ∂sphericalProbability F) =
      ∫⁻ a in Ioo 0 t, ENNReal.ofReal (K a * (ω * Real.sin a ^ n)) := by
    change ∫⁻ x, ENNReal.ofReal (K (sphericalRotationDistance y x)) ∂sphericalProbability F = _
    rw [lintegral_sphericalProbability_angle n b y hKm]
    change ENNReal.ofReal ω * (∫⁻ a in Ioo 0 π, f a) = _
    have hR : (∫⁻ a in Ioo 0 π, f a) = ∫⁻ a in Ioo 0 t, f a := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro a
      by_cases ha : a ∈ Ioo 0 t
      · have hπ : a ∈ Ioo 0 π := ⟨ha.1, ha.2.trans htm⟩
        rw [indicator_of_mem hπ, indicator_of_mem ha]
      · rw [indicator_of_notMem ha]
        by_cases hπ : a ∈ Ioo 0 π
        · have hta : t ≤ a := le_of_not_gt (fun hh ↦ ha ⟨hπ.1, hh⟩)
          rw [indicator_of_mem hπ]
          simp [f, K, radialCompactGreen_outer n ω t k hta]
        · rw [indicator_of_notMem hπ]
    rw [hR, ← lintegral_const_mul _ hf]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro a ha
    change ENNReal.ofReal ω * (ENNReal.ofReal (Real.sin a ^ n) * ENNReal.ofReal (K a)) =
      ENNReal.ofReal (K a * (ω * Real.sin a ^ n))
    rw [mul_comm (K a), ENNReal.ofReal_mul (mul_nonneg hω.le
      (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨ha.1.le, ha.2.le.trans htm.le⟩) _)),
      ENNReal.ofReal_mul hω.le, mul_assoc]
  have hBD := hEq.trans_le (radialCompactGreen_mass_le n hn hω hC ht htπ hkint hk)
  have hInt : Integrable G (sphericalProbability F) := by
    refine ⟨hM.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have he (x : sphere (0 : F) 1) : ‖G x‖ = G x := Real.norm_of_nonneg (hK₀ _)
    simp_rw [he]
    exact hBD.trans_lt ENNReal.ofReal_lt_top
  have hG₀ : 0 ≤ ∫ x, G x ∂sphericalProbability F := integral_nonneg fun x ↦ hK₀ _
  have hLe : (∫ x, G x ∂sphericalProbability F) ≤ D := by
    have hh : ENNReal.ofReal (∫ x, G x ∂sphericalProbability F) ≤ ENNReal.ofReal D :=
      (ofReal_integral_eq_lintegral_ofReal hInt
        (Eventually.of_forall fun x ↦ hK₀ (sphericalRotationDistance y x))).trans_le hBD
    have hh' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rwa [ENNReal.toReal_ofReal hG₀, ENNReal.toReal_ofReal hD] at hh'
  exact ⟨hInt, hG₀, hLe⟩

end

end YauGap.Rotation
