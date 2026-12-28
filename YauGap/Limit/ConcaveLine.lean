module

public import YauGap.Limit.LineMeasure
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The variation measure of a concave function on a line (Section 6.5) -/

@[expose] public section

namespace YauGap.Limit

open Set Filter Function MeasureTheory
open scoped Topology

variable {D : Set ℝ} {f g : ℝ → ℝ} {a b x : ℝ}

private noncomputable def convexClampedRightDeriv (a b : ℝ) (hab : a ≤ b)
    (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let y : ℝ := projIcc a b hab x
  derivWithin f (Ioi y) y

private theorem convexClampedRightDeriv_mono (hf : ConvexOn ℝ D f) (hab : a ≤ b)
    (hD : Icc a b ⊆ interior D) : Monotone (convexClampedRightDeriv a b hab f) := by
  intro u v huv
  exact hf.monotoneOn_rightDeriv (hD (projIcc a b hab u).property)
    (hD (projIcc a b hab v).property) (monotone_projIcc hab huv)

private theorem convexClampedRightDeriv_eq (hab : a ≤ b) (hx : x ∈ Icc a b) :
    convexClampedRightDeriv a b hab f x = derivWithin f (Ioi x) x := by
  unfold convexClampedRightDeriv
  rw [projIcc_of_mem hab hx]

private theorem continuousAt_secant (hf : ContinuousAt f x) {y : ℝ} (hxy : x ≠ y) :
    ContinuousAt (slope f y) x := by
  simp only [slope_fun_def_field]
  exact (hf.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
    (sub_ne_zero.mpr hxy)

private theorem convexClampedRightDeriv_rightLim (hf : ConvexOn ℝ D f) (hab : a ≤ b)
    (hD : Icc a b ⊆ interior D) (hx : x ∈ Ioo a b) :
    rightLim (convexClampedRightDeriv a b hab f) x = derivWithin f (Ioi x) x := by
  have hmono := convexClampedRightDeriv_mono hf hab hD
  have hxD := hD (Ioo_subset_Icc_self hx)
  refine le_antisymm ?_ ((convexClampedRightDeriv_eq hab (Ioo_subset_Icc_self hx)).symm.trans_le
    (hmono.le_rightLim le_rfl))
  rw [hf.rightDeriv_eq_sInf_slope_of_mem_interior hxD]
  apply le_csInf
  · obtain ⟨y, hxy, hyb⟩ := exists_between hx.2
    exact ⟨slope f x y, mem_image_of_mem _ ⟨interior_subset (hD ⟨hx.1.le.trans hxy.le, hyb.le⟩),
      hxy⟩⟩
  rintro _ ⟨y, ⟨hyD, hxy⟩, rfl⟩
  rw [slope_comm]
  have hcont := hf.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hxD)
  apply le_of_tendsto_of_tendsto (hmono.tendsto_rightLim x)
    (continuousAt_secant hcont hxy.ne).continuousWithinAt
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx), Ioo_mem_nhdsGT hxy]
    with z hz hzxy
  rw [convexClampedRightDeriv_eq hab (Ioo_subset_Icc_self hz), slope_comm]
  exact hf.rightDeriv_le_slope_of_mem_interior (hD (Ioo_subset_Icc_self hz)) hyD hzxy.2

private theorem convexClampedRightDeriv_leftLim (hf : ConvexOn ℝ D f) (hab : a ≤ b)
    (hD : Icc a b ⊆ interior D) (hx : x ∈ Ioo a b) :
    leftLim (convexClampedRightDeriv a b hab f) x = derivWithin f (Iio x) x := by
  have hmono := convexClampedRightDeriv_mono hf hab hD
  have hxD := hD (Ioo_subset_Icc_self hx)
  have hcont := hf.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hxD)
  refine le_antisymm ?_ ?_
  · apply le_of_tendsto_of_tendsto (hmono.tendsto_leftLim x) tendsto_const_nhds
    filter_upwards [Ioo_mem_nhdsLT hx.1] with z hz
    have hzIcc : z ∈ Icc a b := ⟨hz.1.le, hz.2.le.trans hx.2.le⟩
    rw [convexClampedRightDeriv_eq hab hzIcc]
    exact (hf.rightDeriv_le_slope_of_mem_interior (hD hzIcc) (interior_subset hxD) hz.2).trans
      (hf.slope_le_leftDeriv_of_mem_interior (interior_subset (hD hzIcc)) hxD hz.2)
  rw [hf.leftDeriv_eq_sSup_slope_of_mem_interior hxD]
  apply csSup_le
  · obtain ⟨y, hay, hyx⟩ := exists_between hx.1
    exact ⟨slope f x y, mem_image_of_mem _ ⟨interior_subset (hD ⟨hay.le, hyx.le.trans hx.2.le⟩),
      hyx⟩⟩
  rintro _ ⟨y, ⟨hyD, hyx⟩, rfl⟩
  rw [slope_comm]
  apply le_of_tendsto_of_tendsto (continuousAt_secant hcont hyx.ne').continuousWithinAt
    (hmono.tendsto_leftLim x)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx), Ioo_mem_nhdsLT hyx]
    with z hz hzyx
  have hzD := hD (Ioo_subset_Icc_self hz)
  rw [convexClampedRightDeriv_eq hab (Ioo_subset_Icc_self hz)]
  exact (hf.slope_le_leftDeriv_of_mem_interior hyD hzD hzyx.1).trans
    (hf.leftDeriv_le_rightDeriv_of_mem_interior hzD)

/-- Clamp the negative right derivative to an interior closed interval
and take its right-continuous representative on the real line. -/
@[no_expose] noncomputable def concaveLineStieltjes (hg : ConcaveOn ℝ D g) (hab : a ≤ b)
    (hD : Icc a b ⊆ interior D) : StieltjesFunction ℝ :=
  (convexClampedRightDeriv_mono hg.neg hab hD).stieltjesFunction

theorem concaveLineStieltjes_apply (hg : ConcaveOn ℝ D g) (hab : a ≤ b)
    (hD : Icc a b ⊆ interior D) (hx : x ∈ Ioo a b) :
    concaveLineStieltjes hg hab hD x = -derivWithin g (Ici x) x := by
  change rightLim (convexClampedRightDeriv a b hab (-g)) x = _
  rw [convexClampedRightDeriv_rightLim hg.neg hab hD hx]
  rw [derivWithin.neg, derivWithin_Ioi_eq_Ici]

theorem concaveLineStieltjes_leftLim (hg : ConcaveOn ℝ D g) (hab : a ≤ b)
    (hD : Icc a b ⊆ interior D) (hx : x ∈ Ioo a b) :
    leftLim (concaveLineStieltjes hg hab hD) x = -derivWithin g (Iic x) x := by
  have hmono := convexClampedRightDeriv_mono hg.neg hab hD
  change leftLim (rightLim (convexClampedRightDeriv a b hab (-g))) x = _
  rw [leftLim_rightLim (hmono.tendsto_leftLim x),
    convexClampedRightDeriv_leftLim hg.neg hab hD hx]
  rw [← derivWithin.neg]
  exact ((hg.neg.hasDerivWithinAt_leftDeriv_of_mem_interior
    (hD (Ioo_subset_Icc_self hx))).Iic_of_Iio.derivWithin (uniqueDiffWithinAt_Iic x)).symm

/-- The one-dimensional variation measure vanishes on the flat points of a concave function. -/
theorem concaveLineStieltjes_flat_null (hg : ConcaveOn ℝ D g) (hab : a ≤ b)
    (hD : Icc a b ⊆ interior D) {A : Set ℝ} (hA : A ⊆ Ioo a b)
    (hflat : ∀ x ∈ A, HasDerivAt g 0 x) : (concaveLineStieltjes hg hab hD).measure A = 0 :=
  line_variation_flat_null g _ A (fun _x hx => concaveLineStieltjes_apply hg hab hD (hA hx))
    (fun _x hx => concaveLineStieltjes_leftLim hg hab hD (hA hx)) hflat

/-- Integration by parts for the Stieltjes measure on a compact interval.
The triangle `y ≤ x` is integrated first in the Stieltjes variable `y`,
then in the Lebesgue variable `x`. -/
private theorem stieltjes_test_integral (F : StieltjesFunction ℝ) (hab : a ≤ b)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (hφ' : Continuous (deriv φ))
    (hφa : φ a = 0) (hφb : φ b = 0) :
    (∫ y in Ioc a b, φ y ∂F.measure) = -(∫ x in a..b, F x * deriv φ x) := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  let ν := F.measure.restrict (Ioc a b)
  let k (x y : ℝ) := if y ≤ x then deriv φ x else 0
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 (by rw [F.measure_Ioc]; simp)
  have hdi : IntervalIntegrable (deriv φ) volume a b := hφ'.intervalIntegrable a b
  have hk : Integrable (uncurry k) (μ.prod ν) := by
    have heq : uncurry k =
        {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => deriv φ p.1) := by
      funext p
      simp [k, uncurry, indicator_apply]
    rw [heq]
    exact (hdi.1.comp_fst ν).indicator (measurableSet_le measurable_snd measurable_fst)
  have hs : (∫ x in a..b, (F x - F a) * deriv φ x) =
      -(∫ y in Ioc a b, φ y ∂F.measure) := calc
    (∫ x in a..b, (F x - F a) * deriv φ x) =
        ∫ x, (∫ y, k x y ∂ν) ∂μ := by
      rw [intervalIntegral.integral_of_le hab]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      change _ = ∫ y in Ioc a b, k x y ∂F.measure
      rw [show k x = (Iic x).indicator (fun _ => deriv φ x) by
          funext y; simp [k, indicator_apply],
        setIntegral_indicator measurableSet_Iic,
        show Ioc a b ∩ Iic x = Ioc a x by
          ext y
          simp only [mem_inter_iff, mem_Ioc, mem_Iic]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans hx.2⟩, h.2⟩⟩,
        setIntegral_const, measureReal_def, F.measure_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (F.mono hx.1.le)), smul_eq_mul]
    _ = ∫ y, (∫ x, k x y ∂μ) ∂ν := integral_integral_swap hk
    _ = _ := by
      rw [← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro y hy
      change (∫ x in Ioc a b, k x y) = -φ y
      rw [show (fun x => k x y) = (Ici y).indicator (deriv φ) by
          funext x; simp [k, indicator_apply],
        setIntegral_indicator measurableSet_Ici,
        show Ioc a b ∩ Ici y = Icc y b by
          ext x
          simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
          exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hy.1.trans_le h.1, h.2⟩, h.1⟩⟩,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.2,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ => (hφ x).hasDerivAt) (hφ'.intervalIntegrable y b),
        hφb, zero_sub]
  have hz : (∫ x in a..b, F a * deriv φ x) = 0 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => (hφ x).hasDerivAt) hdi,
      hφa, hφb, sub_self, mul_zero]
  simp only [sub_mul] at hs
  rw [intervalIntegral.integral_sub (F.mono.intervalIntegrable.mul_continuousOn hφ'.continuousOn)
    (hdi.const_mul _), hz, sub_zero] at hs
  exact neg_eq_iff_eq_neg.mp hs.symm

/-- The Stieltjes measure represents the negative distributional second
derivative on tests supported in the open interval. Twice continuous
differentiability suffices. -/
theorem concaveLineStieltjes_integral (hg : ConcaveOn ℝ D g) (hab : a ≤ b)
    (hD : Icc a b ⊆ interior D) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hs : tsupport φ ⊆ Ioo a b) :
    (∫ x, φ x ∂(concaveLineStieltjes hg hab hD).measure) =
      -(∫ x, g x * deriv (deriv φ) x) := by
  let F := concaveLineStieltjes hg hab hD
  have hφ' : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have hc₁ : Continuous (deriv φ) := hφ'.continuous
  have hc₂ : Continuous (deriv (deriv φ)) := hφ'.continuous_deriv_one
  have hφz {x : ℝ} (hx : x ∉ Ioo a b) : φ x = 0 :=
    notMem_support.mp (fun h => hx (hs (subset_closure h)))
  have hφ'z {x : ℝ} (hx : x ∉ Ioo a b) : deriv φ x = 0 :=
    deriv_of_notMem_tsupport (fun h => hx (hs h))
  have hφ''z {x : ℝ} (hx : x ∉ Ioo a b) : deriv (deriv φ) x = 0 :=
    deriv_of_notMem_tsupport (fun h => hx (hs (tsupport_deriv_subset h)))
  have ha : a ∉ Ioo a b := fun h => lt_irrefl a h.1
  have hb : b ∉ Ioo a b := fun h => lt_irrefl b h.2
  have hgcont : ContinuousOn g (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hg.continuousOn_interior.mono hD
  have hright : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt g (-F x) (Ioi x) x := by
    simp only [min_eq_left hab, max_eq_right hab]
    intro x hx
    have h := (hg.neg.hasDerivWithinAt_rightDeriv_of_mem_interior
      (hD (Ioo_subset_Icc_self hx))).neg
    have hval : F x = derivWithin (-g) (Ioi x) x := by
      dsimp only [F]
      rw [concaveLineStieltjes_apply hg hab hD hx, derivWithin.neg, derivWithin_Ioi_eq_Ici]
    rw [hval]
    simpa only [neg_neg] using h
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    hgcont hc₁.continuousOn hright
    (fun x _ => ((hφ'.differentiable (by simp) x).hasDerivAt).hasDerivWithinAt)
    F.mono.intervalIntegrable.neg (hc₂.intervalIntegrable a b)
  simp only [hφ'z ha, hφ'z hb, mul_zero, sub_self, zero_sub, neg_mul,
    intervalIntegral.integral_neg, neg_neg] at hparts
  change (∫ x, φ x ∂F.measure) = _
  calc
    _ = ∫ x in Ioc a b, φ x ∂F.measure :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun _ hx => hφz (fun h => hx (Ioo_subset_Ioc_self h)))).symm
    _ = -(∫ x in a..b, F x * deriv φ x) :=
      stieltjes_test_integral F hab (hφ.differentiable (by simp)) hc₁ (hφz ha) (hφz hb)
    _ = -(∫ x in a..b, g x * deriv (deriv φ) x) := congrArg Neg.neg hparts.symm
    _ = _ := by
      rw [intervalIntegral.integral_of_le hab, setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      rw [hφ''z (fun h => hx (Ioo_subset_Ioc_self h)), mul_zero]

end YauGap.Limit
