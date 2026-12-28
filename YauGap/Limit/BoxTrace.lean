module

public import YauGap.Limit.SliceKernel
public import YauGap.Limit.TestMeasure
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! # The negative second derivative on a box

Each direction has a transverse measure and a measurable family of affine
lines. We push the product of the transverse measure and the variation kernel
onto the ambient space. Smooth testing identifies this pushforward. -/

@[expose] public noncomputable section
namespace YauGap.Limit

open MeasureTheory ProbabilityTheory Function Set
open scoped ENNReal ContDiff MeasureTheory

universe u_1 u_2
variable {E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An inner strip with room to take one-sided derivatives on both sides.
The two outer endpoints may depend on the chosen direction. -/
structure LineBox (P : Type u_2) [MeasurableSpace P] (U D : Set E) where
  line : P → ℝ →ᵃ[ℝ] E
  meas : Measurable (fun z : P × ℝ => line z.1 z.2)
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  hab : a ≤ b
  hcd : c ≤ d
  inner : Icc c d ⊆ Ioo a b
  wide : ∀ p, Icc a b ⊆ line p ⁻¹' interior D
  narrow : ∀ p, line p ⁻¹' U ⊆ Ioo c d

namespace LineBox

variable {P : Type u_2} [MeasurableSpace P] {D U : Set E} {w : E → ℝ}
variable (B : LineBox P U D)

omit [BorelSpace E] in
theorem room (p : P) : Icc B.a B.b ⊆ interior (B.line p ⁻¹' D) :=
  (B.wide p).trans (preimage_interior_subset_interior_preimage
    (B.line p).continuous_of_finiteDimensional)

omit [BorelSpace E] in
theorem slice_meas (hm : Measurable w) (x : ℝ) (_ : x ∈ Ioo B.a B.b) :
    Measurable (fun p => w (B.line p x)) :=
  hm.comp (B.meas.comp measurable_prodMk_right)

variable (hc : ConcaveOn ℝ D w) (hm : Measurable w) (τ : Measure P) [SFinite τ]

/-- The actual pushforward of the variation measures in this direction. -/
def variation (hc : ConcaveOn ℝ D w) (hm : Measurable w) (τ : Measure P) [SFinite τ] :
    Measure E :=
  (τ ⊗ₘ concaveSliceKernel (fun p => hc.comp_affineMap (B.line p)) B.hab B.room
    (B.slice_meas hm) B.hcd B.inner).map (fun z => B.line z.1 z.2)

omit [BorelSpace E] in
theorem variation_flat_null {A : Set E} (hA : MeasurableSet A)
    (hflat : ∀ x ∈ A, HasFDerivAt w (0 : E →L[ℝ] ℝ) x) :
    B.variation hc hm τ A = 0 := by
  unfold variation
  rw [Measure.map_apply B.meas hA]
  apply concaveSliceKernel_compProd_flat_null _ _ _ _ _ _ _ (B.meas hA)
  intro p t ht _
  exact line_flat_of_frechet (hflat _ ht) (B.line p).hasDerivAt

/-- The coordinate distribution evaluated by a Fubini integral. -/
def action (τ : Measure P) (w φ : E → ℝ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (-(∫ t, (w ∘ B.line p) t * deriv (deriv (φ ∘ B.line p)) t)) ∂τ

theorem lintegral_variation {φ : E → ℝ} (hd : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ U) (hφ : ∀ x, 0 ≤ φ x) :
    (∫⁻ x, ENNReal.ofReal (φ x) ∂B.variation hc hm τ) = B.action τ w φ := by
  have hme := hd.continuous.measurable.ennreal_ofReal
  unfold variation action
  have hm2 : Measurable (fun z : P × ℝ => ENNReal.ofReal (φ (B.line z.1 z.2))) :=
    hme.comp B.meas
  rw [lintegral_map hme B.meas, Measure.lintegral_compProd hm2]
  congr 1
  funext p
  let L : ℝ →ᴬ[ℝ] E := ⟨B.line p, (B.line p).continuous_of_finiteDimensional⟩
  have hpd : ContDiff ℝ 2 (φ ∘ B.line p) :=
    (hd.of_le (m := 2) (by simp)).comp L.contDiff
  have hps : tsupport (φ ∘ B.line p) ⊆ Ioo B.c B.d := by
    exact ((B.line p).continuous_of_finiteDimensional.closure_preimage_subset
      (support φ)).trans ((preimage_mono hs).trans (B.narrow p))
  have hpc : HasCompactSupport (φ ∘ B.line p) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hps.trans Ioo_subset_Icc_self)
  rw [← concaveSliceKernel_integral (fun q => hc.comp_affineMap (B.line q)) B.hab
    B.room (B.slice_meas hm) B.hcd B.inner p hpd hps]
  rw [concaveSliceKernel_apply]
  exact (ofReal_integral_eq_lintegral_ofReal
    (hpd.continuous.integrable_of_hasCompactSupport hpc)
    (Filter.Eventually.of_forall fun t => hφ (B.line p t))).symm

end LineBox

end YauGap.Limit
