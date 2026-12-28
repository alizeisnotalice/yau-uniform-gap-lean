module

public import YauGap.Limit.ConcaveLine
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Measurable kernels of concave line measures (Section 6.5) -/

@[expose] public section

namespace YauGap.Limit

open Set Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory Topology

variable {P : Type*} [MeasurableSpace P]
variable {g : P → ℝ → ℝ} {D : P → Set ℝ} {a b c d t : ℝ}

/-- At a fixed interior point, the right derivative is the limit of secants
at a common sequence of points for all members of the family. -/
theorem measurable_slice_rightDeriv
    (hg : ∀ p, ConcaveOn ℝ (D p) (g p)) (hD : ∀ p, Icc a b ⊆ interior (D p))
    (hm : ∀ x ∈ Ioo a b, Measurable (fun p => g p x)) (ht : t ∈ Ioo a b) :
    Measurable (fun p => derivWithin (g p) (Ici t) t) := by
  obtain ⟨u, _, htu, hu⟩ := exists_seq_strictAnti_tendsto' ht.2
  have hu' : Tendsto u atTop (𝓝[>] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu
      (Eventually.of_forall fun n => (htu n).1)
  apply measurable_of_tendsto_metrizable
    (f := fun n p => slope (g p) t (u n))
  · intro n
    rw [show (fun p => slope (g p) t (u n)) =
        (fun p => (g p (u n) - g p t) / (u n - t)) by
      funext p
      rw [slope_def_field]]
    exact ((hm _ ⟨ht.1.trans (htu n).1, (htu n).2⟩).sub (hm _ ht)).div_const _
  · apply tendsto_pi_nhds.2
    intro p
    have hi := hD p (Ioo_subset_Icc_self ht)
    have h := ((hg p).neg.hasDerivWithinAt_rightDeriv_of_mem_interior hi).neg
    have hp : HasDerivWithinAt (g p) (derivWithin (g p) (Ioi t) t) (Ioi t) t := by
      simpa only [derivWithin.neg, neg_neg] using h
    rw [← derivWithin_Ioi_eq_Ici]
    exact ((hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ioi t from lt_irrefl t)).1 hp).comp hu'

private theorem measurable_slice_stieltjes
    (hg : ∀ p, ConcaveOn ℝ (D p) (g p)) (hab : a ≤ b)
    (hD : ∀ p, Icc a b ⊆ interior (D p))
    (hm : ∀ x ∈ Ioo a b, Measurable (fun p => g p x)) (ht : t ∈ Ioo a b) :
    Measurable (fun p => concaveLineStieltjes (hg p) hab (hD p) t) := by
  simp_rw [concaveLineStieltjes_apply _ _ _ ht]
  exact (measurable_slice_rightDeriv hg hD hm ht).neg

/-- The Stieltjes measures restricted to a half-open subinterval form a
measurable family. Use the half-open interval first so that the CDF is a
difference of values at points of the larger open interval. -/
private theorem measurable_slice_measure_Ioc
    (hg : ∀ p, ConcaveOn ℝ (D p) (g p)) (hab : a ≤ b)
    (hD : ∀ p, Icc a b ⊆ interior (D p))
    (hm : ∀ x ∈ Ioo a b, Measurable (fun p => g p x))
    (hcd : c ≤ d) (hinner : Icc c d ⊆ Ioo a b) :
    Measurable (fun p => (concaveLineStieltjes (hg p) hab (hD p)).measure.restrict (Ioc c d)) := by
  let F (p : P) := concaveLineStieltjes (hg p) hab (hD p)
  let m (p : P) := (F p).measure.restrict (Ioc c d)
  have hfinite (p : P) : IsFiniteMeasure (m p) :=
    isFiniteMeasure_restrict.2 (by rw [(F p).measure_Ioc]; exact ENNReal.ofReal_ne_top)
  have hmeas (x : ℝ) (hx : x ∈ Icc c d) :
      Measurable (fun p => (F p).measure (Ioc c x)) := by
    simp_rw [StieltjesFunction.measure_Ioc]
    exact ((measurable_slice_stieltjes hg hab hD hm (hinner hx)).sub
      (measurable_slice_stieltjes hg hab hD hm (hinner ⟨le_rfl, hcd⟩))).ennreal_ofReal
  change Measurable m
  refine .measure_of_isPiSystem (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [show (fun p => m p (Iic x)) = fun p => (F p).measure (Ioc c (min d x)) by
      funext p
      rw [Measure.restrict_apply measurableSet_Iic]
      congr 1
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]
      tauto]
    by_cases hx : c ≤ x
    · exact hmeas _ ⟨le_min hcd hx, min_le_left _ _⟩
    · rw [Ioc_eq_empty (by exact not_lt.mpr ((min_le_right d x).trans (le_of_not_ge hx)))]
      simp
  · have h_univ (p : P) : m p univ = (F p).measure (Ioc c d) :=
      Measure.restrict_apply_univ (Ioc c d)
    simp_rw [h_univ]
    exact hmeas d ⟨hcd, le_rfl⟩

/-- Kernel of the line variation measures on the open interval `(c,d)`.
The outer closed interval stays in the interior of each concavity domain. -/
@[no_expose] noncomputable def concaveSliceKernel
    (hg : ∀ p, ConcaveOn ℝ (D p) (g p)) (hab : a ≤ b)
    (hD : ∀ p, Icc a b ⊆ interior (D p))
    (hm : ∀ x ∈ Ioo a b, Measurable (fun p => g p x))
    (hcd : c ≤ d) (hinner : Icc c d ⊆ Ioo a b) : Kernel P ℝ :=
  let κ : Kernel P ℝ := ⟨_, measurable_slice_measure_Ioc hg hab hD hm hcd hinner⟩
  κ.restrict (measurableSet_Ioo : MeasurableSet (Ioo c d))

theorem concaveSliceKernel_apply
    (hg : ∀ p, ConcaveOn ℝ (D p) (g p)) (hab : a ≤ b)
    (hD : ∀ p, Icc a b ⊆ interior (D p))
    (hm : ∀ x ∈ Ioo a b, Measurable (fun p => g p x))
    (hcd : c ≤ d) (hinner : Icc c d ⊆ Ioo a b) (p : P) :
    concaveSliceKernel hg hab hD hm hcd hinner p =
      (concaveLineStieltjes (hg p) hab (hD p)).measure.restrict (Ioo c d) := by
  unfold concaveSliceKernel
  rw [Kernel.restrict_apply, Kernel.coe_mk, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioc_self]

private theorem kernel_sfinite_of_finite_values {X : Type*} [MeasurableSpace X]
    (κ : Kernel P X) (hfin : ∀ p, κ p univ ≠ ∞) : IsSFiniteKernel κ := by
  classical
  let massClass (p : P) : ℕ := ⌈(κ p univ).toReal⌉₊
  have hclass : Measurable massClass :=
    Nat.measurable_ceil.comp (κ.measurable_coe MeasurableSet.univ).ennreal_toReal
  let κs (n : ℕ) : Kernel P X :=
    Kernel.piecewise (hclass (measurableSet_singleton n)) κ 0
  refine ⟨⟨κs, fun n => ⟨n, ENNReal.natCast_lt_top n, ?_⟩, ?_⟩⟩
  · intro p
    rw [show κs n p univ = if massClass p = n then κ p univ else 0 by
      simp [κs, Kernel.piecewise_apply', mem_preimage]]
    split_ifs with hp
    · have hle : (κ p univ).toReal ≤ n := (Nat.ceil_le.mp hp.le)
      simpa [ENNReal.ofReal_toReal (hfin p)] using ENNReal.ofReal_le_ofReal hle
    · exact bot_le
  · ext p s hs
    rw [Kernel.sum_apply' _ _ hs]
    have heq (n : ℕ) : κs n p s = if n = massClass p then κ p s else 0 := by
      simp [κs, Kernel.piecewise_apply', eq_comm]
    simp_rw [heq, tsum_ite_eq]

instance concaveSliceKernel_sfinite
    (hg : ∀ p, ConcaveOn ℝ (D p) (g p)) (hab : a ≤ b)
    (hD : ∀ p, Icc a b ⊆ interior (D p))
    (hm : ∀ x ∈ Ioo a b, Measurable (fun p => g p x))
    (hcd : c ≤ d) (hinner : Icc c d ⊆ Ioo a b) :
    IsSFiniteKernel (concaveSliceKernel hg hab hD hm hcd hinner) := by
  apply kernel_sfinite_of_finite_values
  intro p
  rw [concaveSliceKernel_apply, Measure.restrict_apply_univ]
  have hfin : (concaveLineStieltjes (hg p) hab (hD p)).measure (Ioc c d) ≠ ∞ := by
    rw [StieltjesFunction.measure_Ioc]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top hfin (measure_mono Ioo_subset_Ioc_self)

/-- Evaluation on any fixed Borel set in the line is measurable. -/
theorem measurable_concaveSlice_measure
    (hg : ∀ p, ConcaveOn ℝ (D p) (g p)) (hab : a ≤ b)
    (hD : ∀ p, Icc a b ⊆ interior (D p))
    (hm : ∀ x ∈ Ioo a b, Measurable (fun p => g p x))
    (hcd : c ≤ d) (hinner : Icc c d ⊆ Ioo a b) {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (fun p =>
      (concaveLineStieltjes (hg p) hab (hD p)).measure (B ∩ Ioo c d)) := by
  have h := (concaveSliceKernel hg hab hD hm hcd hinner).measurable_coe hB
  simpa only [concaveSliceKernel_apply, Measure.restrict_apply hB] using h

/-- The product with the transverse measure integrates every measurable
section against its one-dimensional concave variation measure. -/
theorem concaveSliceKernel_compProd_apply
    (hg : ∀ p, ConcaveOn ℝ (D p) (g p)) (hab : a ≤ b)
    (hD : ∀ p, Icc a b ⊆ interior (D p))
    (hm : ∀ x ∈ Ioo a b, Measurable (fun p => g p x))
    (hcd : c ≤ d) (hinner : Icc c d ⊆ Ioo a b) (μ : Measure P) [SFinite μ]
    {A : Set (P × ℝ)} (hA : MeasurableSet A) :
    (μ ⊗ₘ concaveSliceKernel hg hab hD hm hcd hinner) A =
      ∫⁻ p, (concaveLineStieltjes (hg p) hab (hD p)).measure
        (Prod.mk p ⁻¹' A ∩ Ioo c d) ∂μ := by
  rw [Measure.compProd_apply hA]
  congr 1
  funext p
  rw [concaveSliceKernel_apply, Measure.restrict_apply (measurable_prodMk_left hA)]

/-- The product measure of the line kernels gives zero mass to a measurable
set where the line derivatives vanish. -/
theorem concaveSliceKernel_compProd_flat_null
    (hg : ∀ p, ConcaveOn ℝ (D p) (g p)) (hab : a ≤ b)
    (hD : ∀ p, Icc a b ⊆ interior (D p))
    (hm : ∀ x ∈ Ioo a b, Measurable (fun p => g p x))
    (hcd : c ≤ d) (hinner : Icc c d ⊆ Ioo a b) (μ : Measure P) [SFinite μ]
    {A : Set (P × ℝ)} (hA : MeasurableSet A)
    (hflat : ∀ p t, (p, t) ∈ A → t ∈ Ioo c d → HasDerivAt (g p) 0 t) :
    (μ ⊗ₘ concaveSliceKernel hg hab hD hm hcd hinner) A = 0 := by
  rw [concaveSliceKernel_compProd_apply hg hab hD hm hcd hinner μ hA]
  have hz (p : P) : (concaveLineStieltjes (hg p) hab (hD p)).measure
      (Prod.mk p ⁻¹' A ∩ Ioo c d) = 0 :=
    concaveLineStieltjes_flat_null (hg p) hab (hD p)
      (fun _ ht => hinner (Ioo_subset_Icc_self ht.2)) (fun t ht => hflat p t ht.1 ht.2)
  simp only [hz, lintegral_zero]

/-- On each line, the kernel represents the negative distributional second
derivative on twice continuously differentiable tests supported in the open interval. -/
theorem concaveSliceKernel_integral
    (hg : ∀ p, ConcaveOn ℝ (D p) (g p)) (hab : a ≤ b)
    (hD : ∀ p, Icc a b ⊆ interior (D p))
    (hm : ∀ x ∈ Ioo a b, Measurable (fun p => g p x))
    (hcd : c ≤ d) (hinner : Icc c d ⊆ Ioo a b) (p : P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hs : tsupport φ ⊆ Ioo c d) :
    (∫ t, φ t ∂concaveSliceKernel hg hab hD hm hcd hinner p) =
      -(∫ t, g p t * deriv (deriv φ) t) := by
  rw [concaveSliceKernel_apply, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact concaveLineStieltjes_integral (hg p) hab (hD p) hφ
      (hs.trans (Ioo_subset_Icc_self.trans hinner))
  · exact fun _ ht => notMem_support.mp (fun h => ht (hs (subset_closure h)))

/-- Fubini's test identity for the measure assembled from the line kernels. -/
theorem concaveSliceKernel_compProd_integral
    (hg : ∀ p, ConcaveOn ℝ (D p) (g p)) (hab : a ≤ b)
    (hD : ∀ p, Icc a b ⊆ interior (D p))
    (hm : ∀ x ∈ Ioo a b, Measurable (fun p => g p x))
    (hcd : c ≤ d) (hinner : Icc c d ⊆ Ioo a b) (μ : Measure P) [SFinite μ]
    {φ : P × ℝ → ℝ} (hφ : ∀ p, ContDiff ℝ 2 (fun t => φ (p, t)))
    (hs : ∀ p, tsupport (fun t => φ (p, t)) ⊆ Ioo c d)
    (hi : Integrable φ (μ ⊗ₘ concaveSliceKernel hg hab hD hm hcd hinner)) :
    (∫ z, φ z ∂(μ ⊗ₘ concaveSliceKernel hg hab hD hm hcd hinner)) =
      -(∫ p, (∫ t, g p t * deriv (deriv (fun r => φ (p, r))) t) ∂μ) := by
  rw [Measure.integral_compProd hi, ← integral_neg]
  congr 1
  funext p
  exact concaveSliceKernel_integral hg hab hD hm hcd hinner p (hφ p) (hs p)

/-- Specialization to restrictions of one concave function along a
measurable family of affine lines. -/
noncomputable def affineSliceKernel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {C : Set E} {w : E → ℝ} (hw : ConcaveOn ℝ C w) (hwm : Measurable w)
    (L : P → ℝ →ᵃ[ℝ] E) (hL : ∀ x ∈ Ioo a b, Measurable (fun p => L p x))
    (hab : a ≤ b) (hD : ∀ p, Icc a b ⊆ L p ⁻¹' interior C)
    (hcd : c ≤ d) (hinner : Icc c d ⊆ Ioo a b) : Kernel P ℝ :=
  concaveSliceKernel (fun p => hw.comp_affineMap (L p)) hab
    (fun p => (hD p).trans (preimage_interior_subset_interior_preimage
      (L p).continuous_of_finiteDimensional))
    (fun x hx => hwm.comp (hL x hx)) hcd hinner

end YauGap.Limit
