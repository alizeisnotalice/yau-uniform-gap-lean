module

public import YauGap.Spectral.NormalChainCampanato
public import YauGap.Spectral.NormalChainSphereVolume
public import YauGap.Spectral.NormalChainDensity

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

variable {n : ℕ}

theorem normal_chain_density_ball_real {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X→ℝ) (hf : Integrable f μ) (h₀ : 0≤ᵐ[μ] f)
    {s : Set X} (hs : MeasurableSet s) :
    (normalChainDensity μ f).real s = ∫ y in s,f y ∂μ := by
  rw [← MeasureTheory.integral_indicator hs]
  have h := normal_chain_density_integral μ f (s.indicator (fun _=>1)) hf.aemeasurable h₀
  rw [integral_indicator hs,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ] at h
  refine h.trans (integral_congr_ae (ae_of_all _ fun y=>?_))
  by_cases hy:y∈s <;> simp [hy]

theorem normal_chain_sphereValue_subtype_memLp (p : sphereMeanZeroSpace n) (d : ℝ) :
    MemLp (fun y:BesselTraceSphere (E (n+2))=>normalChainFullValue p d y.val) 2 (normalChainSphereVolume n) := by
  have h := normal_chain_full_value_memLp p d
  rw [← normal_chain_sphereVolume_map n] at h
  exact h.comp_of_map measurable_subtypeVal.aemeasurable

/-- Actual local variance of the shifted limit potential, controlled by
the corresponding limiting positive energy measure. -/
theorem normal_chain_sphere_full_oscillation
    (p : sphereMeanZeroSpace n) (d : ℝ) (η : Measure (BesselTraceSphere (E (n+2)))) [IsFiniteMeasure η]
    (hη : normalChainDensity (sphereVolume n)
      (fun y=>‖sideGradientL2 (unitSphere n) p.val y‖^2) ≤ η.map Subtype.val)
    (x : BesselTraceSphere (E (n+2))) {r : ℝ} (hr : 0<r) (hr₁ : r≤1/2) :
    let f : BesselTraceSphere (E (n+2))→ℝ := fun y=>normalChainFullValue p d y.val
    Poincare.errorSq (normalChainSphereVolume n) (ball x r) f (normalChainMean (normalChainSphereVolume n) f x r) ≤
      (16*(2:ℝ)^(2*(n+1)))*r^2 * η.real (ball x (2*r)) := by
  let : IsFiniteMeasure (sphereVolume n) := finite_sphereVolume n
  let f := normalChainFullValue p d
  let g := sideGradientL2 (unitSphere n) p.val
  have hf := normal_chain_full_value_memLp p d
  have hg : MemLp (g : E (n+2)→E (n+2)) 2 (sphereVolume n) := by rw [← sideMeasure_unitSphere];exact Lp.memLp _
  have hmean : normalChainMean (normalChainSphereVolume n)
      (fun y:BesselTraceSphere (E (n+2))=>f y.val) x r =
      Poincare.center (sphereVolume n) (ball (x:E (n+2)) r) f := by
    unfold normalChainMean Poincare.center
    rw [normal_chain_sphereVolume_ball,normal_chain_sphereVolume_ball_integral f hf.aestronglyMeasurable]
  have hOsc := normal_chain_full_poincare_jet n x.val
    (by simpa only [mem_sphere,dist_zero_right] using x.property) hr hr₁ p d
  dsimp only
  rw [hmean]
  unfold Poincare.errorSq at *
  let A := Poincare.center (sphereVolume n) (ball (x:E (n+2)) r) f
  have hM : AEStronglyMeasurable (fun y:E (n+2)=>(f y-A)^2) (sphereVolume n) :=
    ((hf.sub (memLp_const A)).integrable_sq).aestronglyMeasurable
  rw [normal_chain_sphereVolume_ball_integral (fun y:E (n+2)=>(f y-A)^2) hM x r]
  refine hOsc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← normal_chain_density_ball_real _ _ hg.norm.integrable_sq (ae_of_all _ fun _=>sq_nonneg _) measurableSet_ball]
  rw [measureReal_def,measureReal_def,normal_chain_spherical_ball_mass]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hη _)

end YauGap.Spectral
