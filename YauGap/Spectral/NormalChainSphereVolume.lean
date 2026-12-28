module

public import YauGap.Spectral.NormalChainFullPoincare
public import YauGap.Spectral.NormalChainSphereMeasure
public import Mathlib.MeasureTheory.Covering.DensityTheorem

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit

namespace YauGap.Spectral

noncomputable def normalChainSphereVolume (n : ℕ) :=
  normalChainSphericalMeasure (sphereVolume n)

theorem normal_chain_sphereVolume_map (n : ℕ) :
    (normalChainSphereVolume n).map Subtype.val=sphereVolume n :=
  normal_chain_spherical_measure_map _ (by rw [bessel_trace_sphere_volume_eq];exact ae_restrict_mem isClosed_sphere.measurableSet)

instance normal_chain_sphereVolume_finite (n : ℕ) : IsFiniteMeasure (normalChainSphereVolume n) := by
  let : IsFiniteMeasure (sphereVolume n) := finite_sphereVolume n
  exact inferInstanceAs (IsFiniteMeasure (normalChainSphericalMeasure (sphereVolume n)))

theorem normal_chain_spherical_ball_mass {n : ℕ} (μ : Measure (BesselTraceSphere (E (n+2))))
    (x : BesselTraceSphere (E (n+2))) (r : ℝ) :
    μ (ball x r) = (μ.map Subtype.val) (ball (x:E (n+2)) r) := by
  rw [Measure.map_apply measurable_subtypeVal measurableSet_ball]
  rfl

theorem normal_chain_sphereVolume_ball {n : ℕ} (x : BesselTraceSphere (E (n+2))) (r : ℝ) :
    (normalChainSphereVolume n).real (ball x r)=(sphereVolume n).real (ball (x:E (n+2)) r) := by
  rw [measureReal_def,normal_chain_spherical_ball_mass,normal_chain_sphereVolume_map,measureReal_def]

theorem normal_chain_sphereVolume_bounds (n : ℕ) :
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ x : BesselTraceSphere (E (n+2)),∀ r:ℝ,0 < r → r ≤ 1/2 →
      c*r^(n+1) ≤ (normalChainSphereVolume n).real (ball x r) ∧
      (normalChainSphereVolume n).real (ball x r) ≤ C*r^(n+1) := by
  obtain ⟨c,C,hc,hC,h⟩ := normal_chain_sphere_ball_volume n
  exact ⟨c,C,hc,hC,fun x r hr h₁=>by
    rw [normal_chain_sphereVolume_ball]
    exact h x (by simpa only [mem_sphere,dist_zero_right] using x.property) r hr h₁⟩

theorem normal_chain_sphereVolume_integral {n : ℕ} (F : E (n+2)→ℝ)
    (hF : AEStronglyMeasurable F (sphereVolume n)) :
    (∫ y : BesselTraceSphere (E (n+2)),F y.val ∂normalChainSphereVolume n) =
      ∫ y,F y ∂sphereVolume n := by
  have h : AEStronglyMeasurable F ((normalChainSphereVolume n).map Subtype.val) :=
    (normal_chain_sphereVolume_map n).symm ▸ hF
  exact (integral_map measurable_subtypeVal.aemeasurable h).symm.trans
    (congrArg (fun μ=>∫ y,F y ∂μ) (normal_chain_sphereVolume_map n))

theorem normal_chain_sphereVolume_ball_integral {n : ℕ} (F : E (n+2)→ℝ)
    (hF : AEStronglyMeasurable F (sphereVolume n)) (x : BesselTraceSphere (E (n+2))) (r : ℝ) :
    (∫ y in ball x r,F y.val ∂normalChainSphereVolume n) =
      ∫ y in ball (x:E (n+2)) r,F y ∂sphereVolume n := by
  rw [← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball]
  have hm := normal_chain_sphereVolume_integral ((ball (x:E (n+2)) r).indicator F) (hF.indicator measurableSet_ball)
  exact hm

/-- Uniform local doubling follows from the literal small ball
Jacobian estimates, using open-ball inner and outer comparisons. -/
theorem normal_chain_sphereVolume_doubling (n : ℕ) :
    IsUnifLocDoublingMeasure (normalChainSphereVolume n) := by
  obtain ⟨a,A,ha,hA,hV⟩ := normal_chain_sphereVolume_bounds n
  let C := A*(3:ℝ)^(n+1)/a
  have hC : 0≤C := by dsimp [C];positivity
  refine ⟨⟨Real.toNNReal C,?_⟩⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1/6)] with r hr x
  have h₁ := (hV x r hr.1 (by linarith [hr.2])).1
  have h₂ := (hV x (3*r) (mul_pos (by norm_num) hr.1) (by linarith [hr.2])).2
  have hSub : closedBall x (2*r) ⊆ ball x (3*r) :=
    closedBall_subset_ball (by linarith [hr.1])
  have hUpper : (normalChainSphereVolume n).real (closedBall x (2*r)) ≤
      C*(normalChainSphereVolume n).real (closedBall x r) := by
    calc
      _ ≤ (normalChainSphereVolume n).real (ball x (3*r)) := measureReal_mono hSub
      _ ≤ A*(3*r)^(n+1) := h₂
      _ = C*(a*r^(n+1)) := by dsimp [C];rw [mul_pow];field_simp [ha.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (h₁.trans (measureReal_mono ball_subset_closedBall)) hC
  have hE := ENNReal.ofReal_le_ofReal hUpper
  rw [measureReal_def,measureReal_def,ENNReal.ofReal_mul hC,
    ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)] at hE
  exact hE

end YauGap.Spectral
