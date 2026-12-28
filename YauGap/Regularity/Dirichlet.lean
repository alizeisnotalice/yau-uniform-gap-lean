module

public import YauGap.Green.Field
public import YauGap.Regularity.Jet

/-! # Poincaré inequality for tests with compact support in a ball -/

@[expose] public noncomputable section

namespace YauGap.Regularity

open MeasureTheory Filter Set Metric Geometry Green
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ} {c x : E n} {r : ℝ} {f : E n → ℝ}

def radialField (c : E n) (f : E n → ℝ) (x : E n) : E n :=
  (f x * f x) • (x - c)

theorem radialField_support (c : E n) (f : E n → ℝ) :
    tsupport (radialField c f) ⊆ tsupport f :=
  (tsupport_smul_subset_left (fun x => f x * f x) (fun x => x - c)).trans
    tsupport_mul_subset_left

theorem divergence_radialField (hf : ContDiff ℝ ∞ f) (c x : E n) :
    euclideanDivergence (radialField c f) x =
      (n : ℝ) * (f x) ^ 2 + 2 * f x * ⟪gradient f x, x - c⟫_ℝ := by
  have hd := (hf.differentiable (by simp) x).hasFDerivAt
  have hm := hd.mul hd
  have hb : HasFDerivAt (fun y : E n => y - c) (ContinuousLinearMap.id ℝ (E n)) x :=
    (hasFDerivAt_id x).sub_const c
  have hbdiv : euclideanDivergence (fun y : E n => y - c) x = (n : ℝ) := by
    simp [euclideanDivergence, hb.fderiv, coordinateVector, EuclideanSpace.basisFun_apply]
  unfold radialField
  change HasFDerivAt (fun y => f y * f y) _ x at hm
  rw [divergence_smul hm.differentiableAt hb.differentiableAt, hbdiv, hm.fderiv,
    inner_gradient_left]
  change f x * f x * n + (f x * fderiv ℝ f x (x - c) + f x * fderiv ℝ f x (x - c)) = _
  ring

theorem lower_divergence_radialField (hn : 0 < n) (hf : ContDiff ℝ ∞ f)
    (hx : x ∈ closedBall c r) :
    (f x) ^ 2 - 4 * r ^ 2 * ‖gradient f x‖ ^ 2 ≤
      2 * euclideanDivergence (radialField c f) x := by
  have hr : ‖x - c‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
  have h := (abs_real_inner_le_norm (gradient f x) (x - c)).trans
    (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
  have hm : -(‖gradient f x‖ * r * |f x|) ≤ f x * ⟪gradient f x, x - c⟫_ℝ := by
    apply neg_le_of_abs_le
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hn)
  have hs := sq_nonneg (|f x| - 2 * (‖gradient f x‖ * r))
  rw [sub_sq, sq_abs] at hs
  rw [divergence_radialField hf]
  nlinarith only [hs, hm, mul_le_mul_of_nonneg_right hn' (sq_nonneg (f x))]


theorem dirichlet_ball (hn : 0 < n) (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ closedBall c r) :
    (∫ x in closedBall c r, (f x) ^ 2) ≤
      4 * r ^ 2 * ∫ x in closedBall c r, ‖gradient f x‖ ^ 2 := by
  let K := closedBall c r
  have hc : IsCompact K := isCompact_closedBall c r
  have hk := (radialField_support c f).trans hs
  have hsup : HasCompactSupport (radialField c f) :=
    hc.of_isClosed_subset (isClosed_tsupport _) hk
  have hfield : ContDiff ℝ ∞ (radialField c f) :=
    (hf.mul hf).smul (contDiff_id.sub contDiff_const)
  have hzero : (∫ x in K, euclideanDivergence (radialField c f) x) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => euclideanDivergence_off fun hm => hx (hk hm))]
    exact integral_divergence_zero (hfield.of_le (by simp)) hsup
  have hgrad : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp (hf.continuous_fderiv (by simp))
  have hdiv : Continuous (euclideanDivergence (radialField c f)) := by
    have he := funext (divergence_radialField hf c)
    rw [he]
    exact (continuous_const.mul (hf.continuous.pow 2)).add
      ((continuous_const.mul hf.continuous).mul (hgrad.inner (continuous_id.sub continuous_const)))
  have hif : IntegrableOn (fun x => (f x) ^ 2) K :=
    (hf.continuous.pow 2).continuousOn.integrableOn_compact hc
  have hig : IntegrableOn (fun x => ‖gradient f x‖ ^ 2) K :=
    (hgrad.norm.pow 2).continuousOn.integrableOn_compact hc
  have hid : IntegrableOn (euclideanDivergence (radialField c f)) K volume :=
    hdiv.continuousOn.integrableOn_compact hc
  have hi : (∫ x in K, (f x) ^ 2 - 4 * r ^ 2 * ‖gradient f x‖ ^ 2) ≤
      ∫ x in K, 2 * euclideanDivergence (radialField c f) x :=
    setIntegral_mono_on (hif.sub (hig.const_mul _)) (hid.const_mul _)
      hc.measurableSet (fun _ hx => lower_divergence_radialField hn hf hx)
  rw [integral_sub hif (hig.const_mul _), integral_const_mul, integral_const_mul,
    hzero, mul_zero] at hi
  exact sub_nonpos.mp hi

end YauGap.Regularity
