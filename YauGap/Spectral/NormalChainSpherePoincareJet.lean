module

public import YauGap.Spectral.NormalChainSpherePoincare

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal MeasureTheory InnerProductSpace Topology

namespace YauGap.Spectral

open YauGap.Harmonic YauGap.Limit YauGap.Geometry

variable {n : ℕ}

abbrev normalChainBallMeasure (n : ℕ) (x : E (n+2)) (r : ℝ) :=
  (sideMeasure (unitSphere n)).restrict (ball x r)

def normalChainRestrictLp (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : E (n+2)) (r : ℝ) :
    Lp V 2 (sideMeasure (unitSphere n)) →L[ℝ] Lp V 2 (normalChainBallMeasure n x r) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by rw [one_smul]; exact Measure.restrict_le_self)

theorem normal_chain_restrict_ae {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : E (n+2)) (r : ℝ) (p : Lp V 2 (sideMeasure (unitSphere n))) :
    (normalChainRestrictLp V x r p : E (n+2) → V) =ᵐ[normalChainBallMeasure n x r] p :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ p

def normalChainBallValue (x : E (n+2)) (r : ℝ) :
    sphereMeanZeroSpace n →L[ℝ] Lp ℝ 2 (normalChainBallMeasure n x r) :=
  (normalChainRestrictLp ℝ x r).comp ((sphereValueL2 n).comp (sphereMeanZeroSpace n).subtypeL)

def normalChainBallGradient (x : E (n+2)) (r : ℝ) :
    sphereMeanZeroSpace n →L[ℝ] Lp (E (n+2)) 2 (normalChainBallMeasure n x r) :=
  (normalChainRestrictLp (E (n+2)) x r).comp ((sideGradientL2 (unitSphere n)).comp
    (sphereMeanZeroSpace n).subtypeL)

def normalChainBallMean (x : E (n+2)) (r : ℝ) :
    Lp ℝ 2 (normalChainBallMeasure n x r) →L[ℝ] ℝ :=
  let _ : IsFiniteMeasure (sideMeasure (unitSphere n)) := finite_sideMeasure _
  ((normalChainBallMeasure n x r).real univ)⁻¹ •
    innerSL ℝ (Lp.const 2 (normalChainBallMeasure n x r) (1 : ℝ))

def normalChainBallCentered (x : E (n+2)) (r : ℝ) :
    Lp ℝ 2 (normalChainBallMeasure n x r) →L[ℝ] Lp ℝ 2 (normalChainBallMeasure n x r) :=
  let _ : IsFiniteMeasure (sideMeasure (unitSphere n)) := finite_sideMeasure _
  ContinuousLinearMap.id ℝ _ -
    (normalChainBallMean x r).smulRight (Lp.const 2 (normalChainBallMeasure n x r) (1 : ℝ))

theorem normal_chain_ball_value_ae (x : E (n+2)) (r : ℝ) (p : sphereMeanZeroSpace n) :
    (normalChainBallValue x r p : E (n+2) → ℝ) =ᵐ[normalChainBallMeasure n x r] sphereValueL2 n p.val :=
  normal_chain_restrict_ae x r _

theorem normal_chain_ball_grad_ae (x : E (n+2)) (r : ℝ) (p : sphereMeanZeroSpace n) :
    (normalChainBallGradient x r p : E (n+2) → E (n+2)) =ᵐ[normalChainBallMeasure n x r]
      sideGradientL2 (unitSphere n) p.val :=
  normal_chain_restrict_ae x r _

theorem normal_chain_ball_mean_eq (x : E (n+2)) (r : ℝ)
    (p : Lp ℝ 2 (normalChainBallMeasure n x r)) :
    normalChainBallMean x r p =
      (∫ y, p y ∂normalChainBallMeasure n x r) / (normalChainBallMeasure n x r).real univ := by
  let : IsFiniteMeasure (sideMeasure (unitSphere n)) := finite_sideMeasure _
  change ((normalChainBallMeasure n x r).real univ)⁻¹ *
    ⟪Lp.const 2 (normalChainBallMeasure n x r) (1:ℝ),p⟫_ℝ = _
  rw [L2.inner_def]
  have H : (∫ y, ⟪Lp.const 2 (normalChainBallMeasure n x r) (1:ℝ) y,p y⟫_ℝ
      ∂normalChainBallMeasure n x r) = ∫ y, p y ∂normalChainBallMeasure n x r := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const (p := (2:ℝ≥0∞)) (μ := normalChainBallMeasure n x r)
      (c := (1:ℝ))] with y hy
    change (Lp.const 2 (normalChainBallMeasure n x r) (1:ℝ)) y = 1 at hy
    rw [hy, Real.inner_apply, one_mul]
  rw [H, div_eq_mul_inv, mul_comm]

theorem normal_chain_ball_centered_ae (x : E (n+2)) (r : ℝ)
    (p : Lp ℝ 2 (normalChainBallMeasure n x r)) :
    (normalChainBallCentered x r p : E (n+2) → ℝ) =ᵐ[normalChainBallMeasure n x r]
      (fun y => p y-normalChainBallMean x r p) := by
  let : IsFiniteMeasure (sideMeasure (unitSphere n)) := finite_sideMeasure _
  let d := normalChainBallMean x r p
  let one := Lp.const 2 (normalChainBallMeasure n x r) (1 : ℝ)
  change (p-d • one : Lp ℝ 2 (normalChainBallMeasure n x r)) =ᵐ[normalChainBallMeasure n x r] _
  filter_upwards [Lp.coeFn_sub p (d • one), Lp.coeFn_smul d one,
    Lp.coeFn_const (p := (2:ℝ≥0∞)) (μ := normalChainBallMeasure n x r) (c := (1:ℝ))] with y h₁ h₂ h₃
  rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply]
  change p y-d*(one y) = _
  rw [show one y = 1 from h₃, mul_one]

theorem normal_chain_ball_measure_eq (x : E (n+2)) (r : ℝ) :
    normalChainBallMeasure n x r = (sphereVolume n).restrict (ball x r) := by
  rw [normalChainBallMeasure, sideMeasure_unitSphere]

theorem normal_chain_ball_oscillation_norm_sq (x : E (n+2)) (r : ℝ)
    (p : sphereMeanZeroSpace n) :
    ‖normalChainBallCentered x r (normalChainBallValue x r p)‖^2 =
      Poincare.errorSq (sphereVolume n) (ball x r) (sphereValueL2 n p.val)
        (Poincare.center (sphereVolume n) (ball x r) (sphereValueL2 n p.val)) := by
  have hMass : (normalChainBallMeasure n x r).real univ = (sphereVolume n).real (ball x r) := by
    rw [normal_chain_ball_measure_eq, measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]
  have hMean : normalChainBallMean x r (normalChainBallValue x r p) =
      Poincare.center (sphereVolume n) (ball x r) (sphereValueL2 n p.val) := by
    rw [normal_chain_ball_mean_eq, hMass, Poincare.center,
      integral_congr_ae (normal_chain_ball_value_ae x r p)]
    congr 1
    exact congrArg (fun μ => ∫ y, sphereValueL2 n p.val y ∂μ) (normal_chain_ball_measure_eq x r)
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  unfold Poincare.errorSq
  rw [← normal_chain_ball_measure_eq]
  apply integral_congr_ae
  filter_upwards [normal_chain_ball_centered_ae x r (normalChainBallValue x r p),
    normal_chain_ball_value_ae x r p] with y hy hz
  rw [hy, Real.inner_apply, hMean, hz]
  ring

theorem normal_chain_ball_gradient_norm_sq (x : E (n+2)) (r : ℝ)
    (p : sphereMeanZeroSpace n) :
    ‖normalChainBallGradient x r p‖^2 =
      ∫ y in ball x r, ‖sideGradientL2 (unitSphere n) p.val y‖^2 ∂sphereVolume n := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← normal_chain_ball_measure_eq]
  apply integral_congr_ae
  filter_upwards [normal_chain_ball_grad_ae x r p] with y hy
  rw [hy, real_inner_self_eq_norm_sq]

/-- Passage to the true weak H¹ limits by closedness of the norm
inequality in the jet space. This supplies local Poincaré directly
for the bulk weak limits in the finite normal chain. -/
theorem normal_chain_sphere_poincare_jet (n : ℕ)
    (x : E (n+2)) (hx : ‖x‖ = 1) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1/2)
    (p : sphereMeanZeroSpace n) :
    Poincare.errorSq (sphereVolume n) (ball x r) (sphereValueL2 n p.val)
      (Poincare.center (sphereVolume n) (ball x r) (sphereValueL2 n p.val)) ≤
      (16*(2:ℝ)^(2*(n+1)))*r^2 *
          ∫ y in ball x (2*r), ‖sideGradientL2 (unitSphere n) p.val y‖^2 ∂sphereVolume n := by
  rw [← normal_chain_ball_oscillation_norm_sq, ← normal_chain_ball_gradient_norm_sq]
  refine (denseRange_centeredSphereJetIn n).induction_on p
    (isClosed_le (((normalChainBallCentered x r).continuous.comp (normalChainBallValue x r).continuous).norm.pow 2)
      (continuous_const.mul ((normalChainBallGradient x (2*r)).continuous.norm.pow 2))) ?_
  intro f
  let g := f.val.val
  have hg : ContDiff ℝ ∞ g := f.val.property
  rw [normal_chain_ball_oscillation_norm_sq, normal_chain_ball_gradient_norm_sq]
  change Poincare.errorSq (sphereVolume n) (ball x r)
    (sphereValueL2 n (sideJetL2 (unitSphere n) g hg))
    (Poincare.center (sphereVolume n) (ball x r) (sphereValueL2 n (sideJetL2 (unitSphere n) g hg))) ≤
      _ * ∫ y in ball x (2*r), ‖sideGradientL2 (unitSphere n) (sideJetL2 (unitSphere n) g hg) y‖^2 ∂sphereVolume n
  have hVal := (sphereValueL2_smooth_ae g hg).filter_mono (ae_mono (le_of_eq (sideMeasure_unitSphere n).symm))
  have hGrad := (sideGradientL2_sideJetL2_ae (D := unitSphere n) g hg).filter_mono
    (ae_mono (le_of_eq (sideMeasure_unitSphere n).symm))
  have he : Poincare.center (sphereVolume n) (ball x r) (sphereValueL2 n (sideJetL2 (unitSphere n) g hg)) =
      Poincare.center (sphereVolume n) (ball x r) g := by
    unfold Poincare.center
    rw [setIntegral_congr_ae measurableSet_ball (hVal.mono fun _ h _ => h)]
  have hLeft : Poincare.errorSq (sphereVolume n) (ball x r)
      (sphereValueL2 n (sideJetL2 (unitSphere n) g hg))
      (Poincare.center (sphereVolume n) (ball x r) (sphereValueL2 n (sideJetL2 (unitSphere n) g hg))) =
      Poincare.errorSq (sphereVolume n) (ball x r) g
        (Poincare.center (sphereVolume n) (ball x r) g) := by
    rw [he, Poincare.errorSq, Poincare.errorSq]
    exact setIntegral_congr_ae measurableSet_ball (hVal.mono fun y hy _ => by rw [hy])
  have hRight : (∫ y in ball x (2*r),
      ‖sideGradientL2 (unitSphere n) (sideJetL2 (unitSphere n) g hg) y‖^2 ∂sphereVolume n) =
      ∫ y in ball x (2*r), ‖roundGradient g y‖^2 ∂sphereVolume n :=
    setIntegral_congr_ae measurableSet_ball (hGrad.mono fun y hy _ => by rw [hy])
  rw [hLeft, hRight]
  exact normal_chain_sphere_poincare_smooth n x hx hr hr₁ g hg

end YauGap.Spectral
