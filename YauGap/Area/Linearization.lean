module

public import YauGap.RayleighChartMeasure
public import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Infinitesimal comparison with the linear image of a regular chart

The normalized Hausdorff measure of a linear image is given by the square
root of the Gram determinant. Strict differentiability makes the distance
comparison uniform over all pairs in a small neighborhood. -/

@[expose] public noncomputable section

namespace YauGap.Area

open Filter Set MeasureTheory Function
open scoped ENNReal NNReal ContDiff Asymptotics Topology MeasureTheory

variable {n m : ℕ} {U : Set (E n)} {X : E n → E m}

/-- A smooth injection whose differential is injective at every point of its domain. -/
def Regular (U : Set (E n)) (X : E n → E m) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ ∞ X U ∧
    (∀ u ∈ U, Injective (fderiv ℝ X u)) ∧ InjOn X U

theorem regular_of_patch {M : Set (E (n+2))} {X : E n → E (n+2)}
    (h : Patch M U X) : Regular U X := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro x hx y hy he
  have hxy : (⟨x, hx⟩ : U) = ⟨y, hy⟩ := h.2.2.2.1.injective he
  exact congrArg Subtype.val hxy

/-- Gram matrix of a parametrization in arbitrary codimension. -/
def chartGram (X : E n → E m) (x : E n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.gram ℝ (fun i => fderiv ℝ X x (EuclideanSpace.basisFun (Fin n) ℝ i))

/-- The chart area density from the induced metric. -/
def jacobian (X : E n → E m) (x : E n) : ℝ :=
  Real.sqrt (chartGram X x).det

theorem jacobian_eq_normDet (X : E n → E m) (x : E n) :
    jacobian X x = (fderiv ℝ X x).toLinearMap.normDet := by
  let D := (fderiv ℝ X x).toLinearMap
  have heq : D.normDet ^ 2 = (chartGram X x).det := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq, D, chartGram, ContinuousLinearMap.coe_coe] using!
      D.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin n) ℝ)
  rw [jacobian, ← heq, Real.sqrt_sq D.normDet_nonneg]

theorem jacobian_pos (h : Regular U X) {x : E n} (hx : x ∈ U) :
    0 < jacobian X x := by
  rw [jacobian_eq_normDet]
  let D := (fderiv ℝ X x).toLinearMap
  have hker : LinearMap.ker D = ⊥ := LinearMap.ker_eq_bot.mpr (h.2.2.1 x hx)
  exact lt_of_le_of_ne D.normDet_nonneg
    (Ne.symm (fun he => (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp he) hker))

theorem linear_image_area (X : E n → E m) (x : E n) (S : Set (E n)) :
    μHE[n] (fderiv ℝ X x '' S) = ENNReal.ofReal (jacobian X x) * volume S := by
  rw [jacobian_eq_normDet]
  simpa only [finrank_euclideanSpace_fin, ContinuousLinearMap.coe_coe] using!
    (fderiv ℝ X x).toLinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume S

/-- A distance comparison on the parameter set transfers to a measure comparison
between its images, without extending the inverse beyond the chart. -/
theorem area_le_of_dist_le {f g : E n → E m} {S : Set (E n)} {K : ℝ≥0}
    (hg : InjOn g S)
    (hfg : ∀ y ∈ S, ∀ z ∈ S, dist (f y) (f z) ≤ (K : ℝ) * dist (g y) (g z)) :
    μHE[n] (f '' S) ≤ (K : ℝ≥0∞)^n * μHE[n] (g '' S) := by
  let G := fun z => f (invFunOn g S z)
  have heq (y) (hy : y ∈ S) : G (g y) = f y := congrArg f (hg.leftInvOn_invFunOn hy)
  have hLip : LipschitzOnWith K G (g '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    rw [heq y hy, heq z hz]
    exact hfg y hy z hz
  have hG : G '' (g '' S) = f '' S := by
    rw [image_image]
    exact Set.EqOn.image_eq (fun y hy => heq y hy)
  rw [← hG]
  exact hausdorffArea_image_le hLip n

private theorem eventually_norm_le {α : Type*} {l : Filter α} {f g : α → E m}
    (h : f ~[l] g) {K : ℝ≥0} (hK : 1 < K) :
    ∀ᶠ t in l, ‖f t‖ ≤ (K : ℝ) * ‖g t‖ := by
  have hε : 0 < (K : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hK)
  filter_upwards [h.isLittleO.bound hε] with t ht
  change ‖f t - g t‖ ≤ _ at ht
  linarith [norm_sub_norm_le (f t) (g t)]

/-- Local two-sided distortion can be made arbitrarily close to one. -/
theorem exists_distortion_neighborhood (h : Regular U X)
    {x : E n} (hx : x ∈ U) {K : ℝ≥0} (hK : 1 < K) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ∀ y ∈ W, ∀ z ∈ W,
      dist (X y) (X z) ≤ (K : ℝ) * dist (fderiv ℝ X x y) (fderiv ℝ X x z) ∧
      dist (fderiv ℝ X x y) (fderiv ℝ X x z) ≤ (K : ℝ) * dist (X y) (X z) := by
  have hD := (h.2.1.contDiffAt (h.1.mem_nhds hx)).hasStrictFDerivAt_fderiv (by simp)
  have hi : Topology.IsInducing (fderiv ℝ X x) :=
    (LinearMap.isClosedEmbedding_of_injective (f := (fderiv ℝ X x).toLinearMap)
      (LinearMap.ker_eq_bot.mpr (h.2.2.1 x hx))).isInducing
  have he := hD.isEquivalent_sub hi
  obtain ⟨S, T, hS, hxS, hT, hxT, hST⟩ := mem_nhds_prod_iff'.mp
    ((eventually_norm_le he hK).and (eventually_norm_le he.symm hK))
  refine ⟨U ∩ (S ∩ T), h.1.inter (hS.inter hT), ⟨hx, hxS, hxT⟩, inter_subset_left, ?_⟩
  intro y hy z hz
  have hv := hST (a := (y,z)) ⟨hy.2.1, hz.2.2⟩
  simpa only [mem_ofPred_eq, dist_eq_norm, map_sub] using! hv

theorem continuousOn_jacobian (h : Regular U X) : ContinuousOn (jacobian X) U := by
  have hd := h.2.1.continuousOn_fderiv_of_isOpen h.1 (by simp)
  have hg : ContinuousOn (chartGram X) U := by
    apply continuousOn_pi.mpr
    intro i
    apply continuousOn_pi.mpr
    intro j
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    exact (hd.clm_apply (continuousOn_const (c := e i))).inner
      (hd.clm_apply (continuousOn_const (c := e j)))
  have hdet : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A.det) := continuous_id.matrix_det
  exact hdet.sqrt.comp_continuousOn hg

end YauGap.Area
