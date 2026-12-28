module

public import YauGap.Limit.BoxTrace
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Identification of the coordinate slice action by smooth testing -/

@[expose] public noncomputable section

namespace YauGap.Limit

open MeasureTheory Set Filter Function
open scoped ENNReal ContDiff MeasureTheory Laplacian Topology

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace P]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The ordinary second derivative along an affine line is the Hessian
applied twice to the constant direction of the line. -/
theorem affineLine_second_deriv (L : ℝ →ᵃ[ℝ] E) {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    deriv (deriv (φ ∘ L)) t =
      iteratedFDeriv ℝ 2 φ (L t) ![L.linear 1, L.linear 1] := by
  have hφd := hφ.differentiable (by simp)
  have hfd : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have h₁ : deriv (φ ∘ L) = fun s => fderiv ℝ φ (L s) (L.linear 1) := by
    funext s
    exact ((hφd (L s)).hasFDerivAt.comp_hasDerivAt s L.hasDerivAt).deriv
  rw [h₁, iteratedFDeriv_two_apply]
  have h₂ := (hfd (L t)).hasFDerivAt.comp_hasDerivAt t L.hasDerivAt
  exact ((h₂.clm_apply (hasDerivAt_const t (L.linear 1))).deriv.trans (by simp))

private theorem direction_integrable {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {D U : Set E} {w φ : E → ℝ} (hw : ContinuousOn w (interior D))
    (hUD : U ⊆ interior D) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (hs : tsupport φ ⊆ U) (v : E) :
    Integrable (fun x => -(w x * iteratedFDeriv ℝ 2 φ x ![v, v])) μ := by
  have hc : Continuous (fun x => iteratedFDeriv ℝ 2 φ x ![v, v]) := by
    have h := hφ.continuous_iteratedFDeriv (m := 2) (by simp)
    fun_prop
  refine (((hw.mono (hs.trans hUD)).mul hc.continuousOn).neg.integrableOn_compact
    hcs).integrable_of_forall_notMem_eq_zero ?_
  intro x hx
  have h0 : iteratedFDeriv ℝ 2 φ x = 0 :=
    notMem_support.mp (fun h => hx (support_iteratedFDeriv_subset 2 h))
  simp [h0]

variable {D U : Set E} {w φ : E → ℝ}

/-- A Lebesgue decomposition into affine lines identifies the real directional
test integral with the slice action. Its sign follows on each line from
concavity before converting the integral to `ENNReal`. -/
theorem LineBox.action_eq_ofReal_direction [FiniteDimensional ℝ E] (B : LineBox P U D)
    (τ : Measure P) [SFinite τ] (μ : Measure E) [IsLocallyFiniteMeasure μ]
    (hUD : U ⊆ interior D)
    (hvol : ((τ.prod volume).map (fun z : P × ℝ => B.line z.1 z.2)).restrict U = μ.restrict U)
    (v : E) (hv : ∀ p, (B.line p).linear 1 = v)
    (hc : ConcaveOn ℝ D w) (hm : Measurable w)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (hs : tsupport φ ⊆ U)
    (hpos : ∀ x, 0 ≤ φ x) :
    B.action τ w φ = ENNReal.ofReal (∫ x, -(w x * iteratedFDeriv ℝ 2 φ x ![v, v]) ∂μ)
      ∧ 0 ≤ ∫ x, -(w x * iteratedFDeriv ℝ 2 φ x ![v, v]) ∂μ := by
  let q (z : P × ℝ) := B.line z.1 z.2
  let F (x : E) := -(w x * iteratedFDeriv ℝ 2 φ x ![v, v])
  have hz (x : E) (hx : x ∉ U) : F x = 0 := by
    have h0 : iteratedFDeriv ℝ 2 φ x = 0 :=
      notMem_support.mp (fun h => hx (hs (support_iteratedFDeriv_subset 2 h)))
    simp [F, h0]
  have hfi : Integrable F μ :=
    direction_integrable hc.continuousOn_interior hUD hφ hcs hs v
  have hmap : Integrable F ((τ.prod volume).map q) := by
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := U) _ hz
    rw [IntegrableOn, hvol]
    exact hfi.integrableOn
  have hprod : Integrable (F ∘ q) (τ.prod volume) := hmap.comp_measurable B.meas
  let J (p : P) := ∫ t, F (q (p, t))
  have hJi : Integrable J τ := hprod.integral_prod_left
  have hj (p : P) : J p = -(∫ t, (w ∘ B.line p) t * deriv (deriv (φ ∘ B.line p)) t) := by
    dsimp only [J, F, q]
    rw [integral_neg]
    simp only [affineLine_second_deriv (B.line p) hφ, hv p, comp_apply]
  have hJn (p : P) : 0 ≤ J p := by
    let L : ℝ →ᴬ[ℝ] E := ⟨B.line p, (B.line p).continuous_of_finiteDimensional⟩
    have hpφ : ContDiff ℝ 2 (φ ∘ B.line p) :=
      (hφ.of_le (m := 2) (by simp)).comp L.contDiff
    have hps : tsupport (φ ∘ B.line p) ⊆ Ioo B.c B.d :=
      ((B.line p).continuous_of_finiteDimensional.closure_preimage_subset
        (support φ)).trans ((preimage_mono hs).trans (B.narrow p))
    rw [hj, ← concaveSliceKernel_integral (fun r => hc.comp_affineMap (B.line r))
      B.hab B.room (B.slice_meas hm) B.hcd B.inner p hpφ hps]
    exact integral_nonneg fun t => hpos (B.line p t)
  have heq : (∫ p, J p ∂τ) = ∫ x, F x ∂μ := calc
    _ = ∫ z, (F ∘ q) z ∂τ.prod volume := (integral_prod _ hprod).symm
    _ = ∫ x, F x ∂(τ.prod volume).map q :=
      (integral_map B.meas.aemeasurable hmap.aestronglyMeasurable).symm
    _ = ∫ x in U, F x ∂(τ.prod volume).map q :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ = ∫ x in U, F x ∂μ := by rw [hvol]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hz
  refine ⟨?_, heq ▸ integral_nonneg hJn⟩
  rw [← heq, ofReal_integral_eq_lintegral_ofReal hJi (Eventually.of_forall hJn)]
  unfold LineBox.action
  simp_rw [hj]

/-- Convert a real distributional trace identity into the smooth-test
identity for the weighted measure and the nonnegative slice actions. -/
theorem coordinate_trace_of_laplacian
    {E P ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace P] [Fintype ι]
    {D U : Set E} (hUD : U ⊆ interior D)
    (e : OrthonormalBasis ι ℝ E) (B : ι → LineBox P U D)
    (τ : ι → Measure P) [∀ i, SFinite (τ i)]
    (ν : Measure E) [IsLocallyFiniteMeasure ν]
    (hvol : ∀ i, (((τ i).prod volume).map (fun z : P × ℝ => (B i).line z.1 z.2)).restrict U =
      ν.restrict U)
    (hv : ∀ i p, ((B i).line p).linear 1 = e i)
    (μarea : Measure E) (V : E → ℝ) (hV : Measurable V) (hVpos : ∀ x ∈ U, 0 ≤ V x)
    (hfin : μarea.withDensity (fun x => ENNReal.ofReal (V x)) U ≠ ⊤)
    {w : E → ℝ} (hc : ConcaveOn ℝ D w) (hm : Measurable w)
    {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (hs : tsupport φ ⊆ U) (hpos : ∀ x, φ x ∈ Icc 0 1)
    (htrace : (∫ x, V x * φ x ∂μarea) = -(∫ x, w x * (Δ φ) x ∂ν)) :
    (∫⁻ x, ENNReal.ofReal (φ x) ∂μarea.withDensity (fun x => ENNReal.ofReal (V x))) =
      ∑ i, (B i).action (τ i) w φ := by
  let F (i : ι) (x : E) := -(w x * iteratedFDeriv ℝ 2 φ x ![e i, e i])
  have hfi (i : ι) : Integrable (F i) ν :=
    direction_integrable hc.continuousOn_interior hUD hφ hcs hs (e i)
  have hact (i : ι) := (B i).action_eq_ofReal_direction (τ i) ν hUD (hvol i)
    (e i) (hv i) hc hm hφ hcs hs (fun x => (hpos x).1)
  have hsum : -(∫ x, w x * (Δ φ) x ∂ν) = ∑ i, ∫ x, F i x ∂ν := by
    rw [← integral_neg, ← integral_finsetSum _ (fun i _ => hfi i)]
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ e, F,
      Finset.mul_sum, Finset.sum_neg_distrib]
  let μ := μarea.withDensity (fun x => ENNReal.ofReal (V x))
  have hint : Integrable φ μ := by
    let : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.2 hfin
    have hi : IntegrableOn φ U μ := Integrable.of_bound hφ.continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hpos x).1]; exact (hpos x).2)
    exact hi.integrable_of_forall_notMem_eq_zero
      (fun x hx => notMem_support.mp (fun h => hx (hs (subset_closure h))))
  change (∫⁻ x, ENNReal.ofReal (φ x) ∂μ) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => (hpos x).1)]
  have hwφ : (∫ x, φ x ∂μ) = ∫ x, V x * φ x ∂μarea := by
    dsimp only [μ]
    rw [integral_withDensity_eq_integral_toReal_smul hV.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ U
    · simp only [ENNReal.toReal_ofReal (hVpos x hx), smul_eq_mul]
    · have hf : φ x = 0 := notMem_support.mp (fun h => hx (hs (subset_closure h)))
      simp [hf]
  rw [hwφ, htrace, hsum, ENNReal.ofReal_sum_of_nonneg fun i _ => (hact i).2]
  exact Finset.sum_congr rfl fun i _ => (hact i).1.symm

end YauGap.Limit
