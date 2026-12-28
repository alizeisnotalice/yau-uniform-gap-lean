module

public import YauGap.Definitions
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Values and first derivatives in a compact parameter region -/

@[expose] public noncomputable section

namespace YauGap.Regularity

open MeasureTheory Filter InnerProductSpace Set
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

/-- The Euclidean value-gradient pair, with the product Hilbert norm. -/
abbrev Jet (n : ℕ) := WithLp 2 (ℝ × E n)

def jet (f : E n → ℝ) (x : E n) : Jet n :=
  WithLp.toLp 2 (f x, gradient f x)

def jetMeasure (K : Set (E n)) : Measure K :=
  volume.comap (fun x : K => x.val)

abbrev JetSpace (K : Set (E n)) := Lp (Jet n) 2 (jetMeasure K)

instance finite_jetMeasure (K : Set (E n)) [CompactSpace K] : IsFiniteMeasure (jetMeasure K) := by
  have hc : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  constructor
  rw [jetMeasure, comap_subtypeVal_apply hc.measurableSet, image_univ, Subtype.range_coe]
  exact hc.measure_lt_top

theorem integral_jetMeasure (K : Set (E n)) [CompactSpace K] (f : E n → ℝ) :
    (∫ x : K, f x ∂jetMeasure K) = ∫ x in K, f x :=
  integral_subtype_comap ((isCompact_iff_compactSpace (s := K)).mpr inferInstance).measurableSet f

theorem norm_jet_sq (f : E n → ℝ) (x : E n) :
    ‖jet f x‖ ^ 2 = (f x) ^ 2 + ‖gradient f x‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖f x‖ ^ 2 + ‖gradient f x‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs]

theorem continuousAt_jet {f : E n → ℝ} {x : E n} (hf : ContDiffAt ℝ ∞ f x) :
    ContinuousAt (jet f) x := by
  have hg : ContinuousAt (gradient f) x :=
    (toDual ℝ (E n)).symm.continuous.continuousAt.comp
      (hf.fderiv_right (m := 1) (by simp)).continuousAt
  exact (WithLp.prod_continuous_toLp 2 ℝ (E n)).continuousAt.comp
    (hf.continuousAt.prodMk hg)

variable {K : Set (E n)} [CompactSpace K] {f g : E n → ℝ}

/-- The function only needs to be smooth in a neighborhood of each member of K. -/
def jetL2 (K : Set (E n)) [CompactSpace K] (f : E n → ℝ) : JetSpace K :=
  ContinuousMap.toLp 2 (jetMeasure K) ℝ (ContinuousMap.mkD (K.domRestrict (jet f)) 0)

theorem jetL2_ae (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) :
    (jetL2 K f : K → Jet n) =ᵐ[jetMeasure K] fun x => jet f x := by
  have hc : ContinuousOn (jet f) K := fun x hx => (continuousAt_jet (hf x hx)).continuousWithinAt
  unfold jetL2
  rw [ContinuousMap.mkD_of_continuousOn hc]
  exact ContinuousMap.coeFn_toLp _ _


theorem jetL2_norm_sq (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) :
    ‖jetL2 K f‖ ^ 2 = ∫ x in K, (f x) ^ 2 + ‖gradient f x‖ ^ 2 := by
  rw [← integral_jetMeasure K, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [jetL2_ae hf] with x hx
  rw [hx, real_inner_self_eq_norm_sq, norm_jet_sq]

theorem jetL2_add (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) :
    jetL2 K (fun y => f y + g y) = jetL2 K f + jetL2 K g := by
  apply Lp.ext
  have hs : ∀ x ∈ K, ContDiffAt ℝ ∞ (fun y => f y + g y) x := fun x hx => (hf x hx).add (hg x hx)
  filter_upwards [jetL2_ae hs, jetL2_ae hf, jetL2_ae hg, Lp.coeFn_add (jetL2 K f) (jetL2 K g)]
    with x hx hu hv he
  rw [he, Pi.add_apply, hx, hu, hv]
  have hd := (((hf x x.property).differentiableAt (by simp)).hasFDerivAt.add
    ((hg x x.property).differentiableAt (by simp)).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => f y + g y) x.val = _ at hd
  unfold jet gradient
  rw [hd, map_add]
  rfl

theorem jetL2_smul (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (c : ℝ) :
    jetL2 K (fun y => c * f y) = c • jetL2 K f := by
  apply Lp.ext
  have hs : ∀ x ∈ K, ContDiffAt ℝ ∞ (fun y => c * f y) x :=
    fun x hx => contDiffAt_const.mul (hf x hx)
  filter_upwards [jetL2_ae hs, jetL2_ae hf, Lp.coeFn_smul c (jetL2 K f)] with x hx hu he
  rw [he, Pi.smul_apply, hx, hu]
  have hd := (((hf x x.property).differentiableAt (by simp)).hasFDerivAt.const_mul c).fderiv
  change fderiv ℝ (fun y => c * f y) x.val = _ at hd
  unfold jet gradient
  rw [hd]
  simp only [map_smulₛₗ, starRingEnd_apply, star_trivial]
  rfl

theorem jetL2_sub (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ g x) :
    jetL2 K (fun y => f y - g y) = jetL2 K f - jetL2 K g := by
  have h := jetL2_add hf (g := fun y => (-1 : ℝ) * g y)
    (fun x hx => contDiffAt_const.mul (hg x hx))
  rw [jetL2_smul hg] at h
  simpa only [neg_one_mul, neg_one_smul, sub_eq_add_neg] using h

end YauGap.Regularity
