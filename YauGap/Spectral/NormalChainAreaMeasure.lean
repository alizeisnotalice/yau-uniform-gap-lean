module

public import YauGap.Spectral.NormalChainAreaRadial
public import YauGap.Spectral.NormalChainSphereMeasure

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry

namespace YauGap.Spectral

variable {n : ℕ} {M : Set (E (n+2))}

noncomputable def normalChainAreaEnergy (M : Set (E (n+2))) (a : E (n+2) → ℝ) :
    Measure (E (n+2)) :=
  (surfaceMeasure M).withDensity (fun y=>ENNReal.ofReal (a y^2))

noncomputable def normalChainAreaDivergence (M : Set (E (n+2))) (a : E (n+2) → ℝ) :
    Measure (E (n+2)) :=
  (surfaceMeasure M).withDensity (fun y=>ENNReal.ofReal (2*|a y| *‖surfaceGradient M a y‖))

theorem normal_chain_area_energy_finite (hM : Hypersurface M) (a : E (n+2) → ℝ)
    (ha : ContDiff ℝ ∞ a) : IsFiniteMeasure (normalChainAreaEnergy M a) := by
  have hI := surface_integrable_of_continuousOn hM (ha.continuous.pow 2).continuousOn
  unfold normalChainAreaEnergy
  apply isFiniteMeasure_withDensity
  have hF := (hasFiniteIntegral_iff_norm _).mp hI.hasFiniteIntegral
  simpa only [Pi.pow_apply,Real.norm_of_nonneg (sq_nonneg _),lt_top_iff_ne_top] using hF

theorem normal_chain_area_divergence_finite (hM : Hypersurface M) (a : E (n+2) → ℝ)
    (ha : ContDiff ℝ ∞ a) : IsFiniteMeasure (normalChainAreaDivergence M a) := by
  have hI : Integrable (fun y=>2*|a y| *‖surfaceGradient M a y‖) (surfaceMeasure M) :=
    surface_integrable_of_continuousOn hM
      ((continuous_const.mul ha.continuous.abs).continuousOn.mul
        (continuousOn_surfaceGradient hM.2.2.2.1 (ha.of_le (by simp))).norm)
  unfold normalChainAreaDivergence
  apply isFiniteMeasure_withDensity
  have hF := (hasFiniteIntegral_iff_norm _).mp hI.hasFiniteIntegral
  exact lt_top_iff_ne_top.mp (by convert hF using 2; ext y; rw [Real.norm_of_nonneg (by positivity)])

theorem normal_chain_area_energy_radial (hM : Hypersurface M) (a : E (n+2) → ℝ)
    (ha : ContDiff ℝ ∞ a) (x : BesselTraceSphere (E (n+2))) :
    BesselTraceRadialBound (normalChainSphericalMeasure (normalChainAreaEnergy M a))
      (normalChainSphericalMeasure (normalChainAreaDivergence M a)) n x := by
  let : IsFiniteMeasure (normalChainAreaEnergy M a) := normal_chain_area_energy_finite hM a ha
  let : IsFiniteMeasure (normalChainAreaDivergence M a) := normal_chain_area_divergence_finite hM a ha
  have hAE : ∀ᵐ y ∂surfaceMeasure M, y ∈ sphere (0:E (n+2)) 1 :=
    (ae_restrict_mem hM.1.measurableSet).mono fun y hy=>by
      simpa only [mem_sphere,dist_zero_right] using hM.2.2.1 y hy
  have hη : ∀ᵐ y ∂normalChainAreaEnergy M a, y ∈ sphere (0:E (n+2)) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le hAE
  have hξ : ∀ᵐ y ∂normalChainAreaDivergence M a, y ∈ sphere (0:E (n+2)) 1 :=
    (withDensity_absolutelyContinuous _ _).ae_le hAE
  apply normal_chain_radial_bound_of_ambient _ _ hη hξ x
  intro b hb hs hB
  let r y := normalChainAngularRadius (x:E (n+2)) y
  let A y := Real.cos (r y)*normalChainRadialCutoff b (r y)
  let B y := Real.sin (r y)*b (r y)
  let Z y := Real.sin (r y)*normalChainRadialCutoff b (r y)
  have hCut := (normal_chain_radial_cutoff_smooth hb hs).1.continuous
  have hr : Continuous r := Real.continuous_arccos.comp (continuous_const.inner continuous_id)
  have hA : Continuous A := (Real.continuous_cos.comp hr).mul (hCut.comp hr)
  have hB' : Continuous B := (Real.continuous_sin.comp hr).mul (hb.continuous.comp hr)
  have hZ : Continuous Z := (Real.continuous_sin.comp hr).mul (hCut.comp hr)
  have hGrad : AEStronglyMeasurable (surfaceGradient M a) (surfaceMeasure M) := by
    rw [surfaceMeasure]
    exact (continuousOn_surfaceGradient hM.2.2.2.1 (ha.of_le (by simp))).aestronglyMeasurable hM.1.measurableSet
  have hD : AEMeasurable (fun y => ENNReal.ofReal (2*|a y| *‖surfaceGradient M a y‖)) (surfaceMeasure M) :=
    (((continuous_const.mul ha.continuous.abs).measurable.aemeasurable).mul hGrad.norm.aemeasurable).ennreal_ofReal
  change (n:ℝ)*(∫ y,A y ∂normalChainAreaEnergy M a)-(∫ y,B y ∂normalChainAreaEnergy M a) ≤
    ∫ y,Z y ∂normalChainAreaDivergence M a
  rw [normalChainAreaEnergy,normalChainAreaDivergence]
  have hηm : AEMeasurable (fun y : E (n+2)=>ENNReal.ofReal (a y^2)) (surfaceMeasure M) :=
    (ha.continuous.pow 2).measurable.ennreal_ofReal.aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hηm (ae_of_all _ fun _=>ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ hηm (ae_of_all _ fun _=>ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul₀ hD (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  have hD₀ (y:E (n+2)) : (ENNReal.ofReal (2*|a y| *‖surfaceGradient M a y‖)).toReal =
      2*|a y| *‖surfaceGradient M a y‖ := ENNReal.toReal_ofReal (by positivity)
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul,hD₀]
  have hI₁ : Integrable (fun y=>a y^2*A y) (surfaceMeasure M) :=
    surface_integrable_of_continuousOn hM ((ha.continuous.pow 2).continuousOn.mul hA.continuousOn)
  have hI₂ : Integrable (fun y=>a y^2*B y) (surfaceMeasure M) :=
    surface_integrable_of_continuousOn hM ((ha.continuous.pow 2).continuousOn.mul hB'.continuousOn)
  have hEq : (∫ y,a y^2*((n:ℝ)*A y-B y) ∂surfaceMeasure M) =
      (n:ℝ)*(∫ y,a y^2*A y ∂surfaceMeasure M)-(∫ y,a y^2*B y ∂surfaceMeasure M) := by
    rw [← integral_const_mul,← integral_sub (hI₁.const_mul _) hI₂]
    exact integral_congr_ae (ae_of_all _ fun y=>by change a y^2*((n:ℝ)*A y-B y) = _;ring)
  rw [← hEq]
  have hx : ‖(x:E (n+2))‖=1 := by simpa only [mem_sphere,dist_zero_right] using x.property
  exact normal_chain_area_weighted_radial hM a ha x hx hb hs (fun t=>(hB t).1)

end YauGap.Spectral
