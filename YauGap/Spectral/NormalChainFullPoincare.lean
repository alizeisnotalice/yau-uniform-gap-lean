module

public import YauGap.Spectral.NormalChainFullValue
public import YauGap.Spectral.NormalChainSpherePoincareJet

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit

namespace YauGap.Spectral

variable {n : ℕ}

theorem normal_chain_full_value_memLp (p : sphereMeanZeroSpace n) (d : ℝ) :
    MemLp (normalChainFullValue p d : E (n+2)→ℝ) 2 (sphereVolume n) := by
  rw [← sideMeasure_unitSphere]
  exact Lp.memLp _

/-- The actual mean of a shifted weak jet shifts by the same
constant, on each ball of positive round volume. -/
theorem normal_chain_full_ball_mean (p : sphereMeanZeroSpace n) (d : ℝ)
    (x : E (n+2)) (r : ℝ) (hVol : 0<(sphereVolume n).real (ball x r)) :
    Poincare.center (sphereVolume n) (ball x r) (normalChainFullValue p d) =
      Poincare.center (sphereVolume n) (ball x r) (sphereValueL2 n p.val)+d := by
  let : IsFiniteMeasure (sphereVolume n) := finite_sphereVolume n
  unfold Poincare.center
  have hP : Integrable (sphereValueL2 n p.val : E (n+2)→ℝ) ((sphereVolume n).restrict (ball x r)) := by
    exact (((Lp.memLp (sphereValueL2 n p.val)).integrable (by norm_num)).mono_measure
      (le_of_eq (sideMeasure_unitSphere n).symm)).restrict
  rw [setIntegral_congr_ae measurableSet_ball ((normal_chain_full_value_ae p d).mono fun y hy _=>hy),
    integral_add hP (integrable_const d),integral_const,smul_eq_mul,measureReal_def,
    Measure.restrict_apply_univ]
  have hNe : ((sphereVolume n) (ball x r)).toReal ≠ 0 := hVol.ne'
  field_simp [hNe]
  rw [measureReal_def]
  ring

theorem normal_chain_full_poincare_jet (n : ℕ) (x : E (n+2)) (hx : ‖x‖=1)
    {r : ℝ} (hr : 0<r) (hr₁ : r≤1/2) (p : sphereMeanZeroSpace n) (d : ℝ) :
    Poincare.errorSq (sphereVolume n) (ball x r) (normalChainFullValue p d)
      (Poincare.center (sphereVolume n) (ball x r) (normalChainFullValue p d)) ≤
      (16*(2:ℝ)^(2*(n+1)))*r^2 *
        ∫ y in ball x (2*r),‖sideGradientL2 (unitSphere n) p.val y‖^2 ∂sphereVolume n := by
  obtain ⟨c,C,hc,_,hV⟩ := normal_chain_sphere_ball_volume n
  have hm : 0<(sphereVolume n).real (ball x r) := (mul_pos hc (pow_pos hr _)).trans_le (hV x hx r hr hr₁).1
  rw [normal_chain_full_ball_mean p d x r hm]
  have hEq : Poincare.errorSq (sphereVolume n) (ball x r) (normalChainFullValue p d)
      (Poincare.center (sphereVolume n) (ball x r) (sphereValueL2 n p.val)+d) =
    Poincare.errorSq (sphereVolume n) (ball x r) (sphereValueL2 n p.val)
      (Poincare.center (sphereVolume n) (ball x r) (sphereValueL2 n p.val)) := by
    unfold Poincare.errorSq
    apply setIntegral_congr_ae measurableSet_ball
    filter_upwards [normal_chain_full_value_ae p d] with y hy _
    rw [hy]
    ring
  rw [hEq]
  exact normal_chain_sphere_poincare_jet n x hx hr hr₁ p

end YauGap.Spectral
