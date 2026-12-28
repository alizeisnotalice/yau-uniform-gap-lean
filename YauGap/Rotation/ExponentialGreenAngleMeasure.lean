module
public import YauGap.Rotation.ExponentialGreenL1
public import YauGap.Rotation.ExponentialMeridianDisintegration

@[expose] public noncomputable section
open Set MeasureTheory MeasureTheory.Measure Real Metric
open scoped ENNReal InnerProductSpace
namespace YauGap.Rotation

variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] [Nontrivial F] [MeasurableSpace F] [BorelSpace F]

/-- The signed radial Bochner law follows from the exact positive meridian
law at the level of actual measure pushforwards. -/
theorem measurePreserving_sphericalRotationDistance (n:ℕ)
    (b:OrthonormalBasis (Fin (n+2)) ℝ F) (y:sphere (0:F) 1):
    MeasurePreserving (sphericalRotationDistance y) (sphericalProbability F)
      (meridianRadiusProbability F n):=by
  have hm:Measurable (sphericalRotationDistance y):=
    (Real.continuous_arccos.comp (continuous_const.inner continuous_subtypeVal)).measurable
  refine ⟨hm,?_⟩
  ext s hs
  let f:ℝ→ℝ≥0∞:=s.indicator 1
  have hf:Measurable f:=measurable_const.indicator hs
  have h1:(∫⁻ a,f a ∂(Measure.map (sphericalRotationDistance y) (sphericalProbability F)))=
      ∫⁻ a,f a ∂meridianRadiusProbability F n:=by
    rw [lintegral_map hf hm,lintegral_sphericalProbability_angle n b y hf,meridianRadiusProbability]
    have hd:Measurable (fun a:ℝ=>ENNReal.ofReal (sphericalRadialAreaRatio F n)*ENNReal.ofReal (Real.sin a^n)):=
      measurable_const.mul (Real.continuous_sin.pow _).measurable.ennreal_ofReal
    rw [lintegral_withDensity_eq_lintegral_mul _ hd hf]
    rw [←lintegral_const_mul _ (f:=fun a:ℝ=>ENNReal.ofReal (Real.sin a^n)*f a) ((Real.continuous_sin.pow n).measurable.ennreal_ofReal.mul hf)]
    apply lintegral_congr
    intro a
    simp only [Pi.mul_apply]
    ac_rfl
  simpa only [f,lintegral_indicator_one hs] using h1

theorem sphericalGlobalGreen_mean_independent (n:ℕ)
    (b:OrthonormalBasis (Fin (n+2)) ℝ F) (y z:sphere (0:F) 1):
    (∫ x,sphericalGlobalGreenRadial F n (sphericalRotationDistance y x) ∂sphericalProbability F)=
    ∫ x,sphericalGlobalGreenRadial F n (sphericalRotationDistance z x) ∂sphericalProbability F:=by
  have hG:Measurable (sphericalGlobalGreenRadial F n):=sphericalGlobalGreen_measurable n
  have H (p:sphere (0:F) 1):
      (∫ x,sphericalGlobalGreenRadial F n (sphericalRotationDistance p x) ∂sphericalProbability F)=
      ∫ a,sphericalGlobalGreenRadial F n a ∂meridianRadiusProbability F n:=by
    have hp:=measurePreserving_sphericalRotationDistance n b p
    rw [←hp.map_eq]
    exact (integral_map hp.measurable.aemeasurable hG.aestronglyMeasurable).symm
  exact (H y).trans (H z).symm

end YauGap.Rotation
