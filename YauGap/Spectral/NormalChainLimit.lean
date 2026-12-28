module

public import YauGap.Spectral.MovingTrace
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Interval Topology

namespace YauGap.Spectral

variable {X : Type*} [MeasurableSpace X]

private theorem integrable_real_of_bound (ν : Measure X) [IsFiniteMeasure ν]
    {f : X → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    Integrable f ν :=
  (integrable_const C).mono' hf.aestronglyMeasurable <|
    ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hC x)

/-- Weak convergence tested against bounded continuous functions. -/
def NormalChainWeakMeasure [TopologicalSpace X] (μ : ℕ → Measure X) (ν : Measure X) : Prop :=
  ∀ f : X → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
    Tendsto (fun i => ∫ x, f x ∂μ i) atTop (𝓝 (∫ x, f x ∂ν))

/-- The positive-measure counterpart of the signed moving multiplier limit. -/
theorem normal_chain_moving_positive_limit [TopologicalSpace X] [OpensMeasurableSpace X]
    (μ : ℕ → Measure X) (ν : Measure X) (M : ℝ≥0∞)
    (hM : M ≠ ∞) (hMass : ∀ i, μ i univ ≤ M) (hWeak : NormalChainWeakMeasure μ ν)
    (u : ℕ → X → ℝ) (W : X → ℝ) (hu : ∀ i, Measurable (u i)) (hW : Continuous W)
    (hMove : MovingInMeasure μ u W) (R : ℝ) (hRange : ∀ x, |W x| ≤ R)
    (F : ℝ → ℝ) (hF : Continuous F) (C : ℝ) (hC : ∀ y, |F y| ≤ C) :
    Tendsto (fun i => ∫ x, F (u i x) ∂μ i) atTop (𝓝 (∫ x, F (W x) ∂ν)) := by
  have hL := moving_bounded_multiplier_integral μ M hM hMass
    u W hu hW.measurable hMove R hRange F hF C hC
  apply (hWeak (fun x => F (W x)) (hF.comp hW) ⟨C, fun x => hC (W x)⟩).congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hL
  let : IsFiniteMeasure (μ i) := ⟨(hMass i).trans_lt (lt_top_iff_ne_top.mpr hM)⟩
  have h₁ : Integrable (fun x => F (u i x)) (μ i) :=
    integrable_real_of_bound (μ i) (hF.measurable.comp (hu i)) C (fun x => hC (u i x))
  have h₂ : Integrable (fun x => F (W x)) (μ i) :=
    integrable_real_of_bound (μ i) (hF.measurable.comp hW.measurable) C (fun x => hC (W x))
  rw [dist_comm, Real.dist_eq, ← integral_sub h₁ h₂]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
    (μ := μ i) (fun x => F (u i x) - F (W x))

/-- The mixed cubic test passes to genuine weak limits of the signed bulk
measure and the positive boundary measure. The functions (P,Q) are the
bounded continuous multipliers supplied by the truncated cubic test. -/
theorem normal_chain_pass_cubic_test [TopologicalSpace X] [OpensMeasurableSpace X]
    (η z : ℕ → Measure X) (zlim : Measure X) (m : ℕ → SignedMeasure X) (mlim : SignedMeasure X)
    (Mη Mz : ℝ≥0∞) (hMη : Mη ≠ ∞) (hMz : Mz ≠ ∞)
    (hη : ∀ i, η i univ ≤ Mη) (hz : ∀ i, z i univ ≤ Mz)
    (hDom : ∀ i, (m i).variation ≤ η i)
    (hWeakZ : NormalChainWeakMeasure z zlim)
    (hWeakM : ∀ f : X → ℝ, Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      Tendsto (fun i => ∫ᵛ x, f x ∂•(m i)) atTop (𝓝 (∫ᵛ x, f x ∂•mlim)))
    (w : ℕ → X → ℝ) (W : X → ℝ) (hw : ∀ i, Measurable (w i)) (hW : Continuous W)
    (hMoveη : MovingInMeasure η w W) (hMovez : MovingInMeasure z w W)
    (R : ℝ) (hWBound : ∀ x, |W x| ≤ R)
    (P Q : ℝ → ℝ) (hP : Continuous P) (hQ : Continuous Q)
    (CP CQ : ℝ) (hPBound : ∀ a, |P a| ≤ CP) (hQBound : ∀ a, |Q a| ≤ CQ)
    (hPMatch : ∀ x, P (W x) = 3 * (W x)^2) (hQMatch : ∀ x, Q (W x) = (W x)^2)
    (hFinite : ∀ i, (∫ᵛ x, P (w i x) ∂•(m i)) = (∫ x, Q (w i x) ∂z i)) :
    3 * (∫ᵛ x, (W x)^2 ∂•mlim) = ∫ x, (W x)^2 ∂zlim := by
  have hm := moving_signed_multiplier_limit η Mη hMη hη m mlim hDom hWeakM
    w W hw hW hMoveη R hWBound P hP CP hPBound
  have hz' := normal_chain_moving_positive_limit z zlim Mz hMz hz hWeakZ
    w W hw hW hMovez R hWBound Q hQ CQ hQBound
  have heq := tendsto_nhds_unique_of_forall hm hz' hFinite
  simp_rw [hPMatch, hQMatch] at heq
  calc
    _ = ∫ᵛ x, (3 : ℝ) • (W x)^2 ∂•mlim :=
      (VectorMeasure.integral_fun_smul mlim (ContinuousLinearMap.lsmul ℝ ℝ) 3
        (fun x => (W x)^2)).symm
    _ = _ := heq

/-- The linear mixed and intrinsic test identities, together with the cubic
identity, force the boundary square moment to vanish. The fourth moment
then vanishes without exchanging or weakening the measure limit. -/
theorem normal_chain_zero_boundary_moments (n : ℝ) (hn : 0 < n)
    (z ω : Measure X) (m : SignedMeasure X) (W : X → ℝ) (cross : ℝ)
    (hW2 : Integrable (fun x => (W x)^2) z)
    (hBulk : (∫ᵛ x, (W x)^2 ∂•m) = (∫ x, (W x)^2 ∂z) - cross)
    (hIntrinsic : (∫ x, (W x)^2 ∂ω) = (n / 2) * (∫ x, (W x)^2 ∂z) - n * cross)
    (hCubic : 3 * (∫ᵛ x, (W x)^2 ∂•m) = ∫ x, (W x)^2 ∂z) :
    (∫ x, (W x)^2 ∂z) = 0 ∧ (W =ᵐ[z] 0) ∧ (∫ x, (W x)^4 ∂z) = 0 := by
  have hz₀ : 0 ≤ ∫ x, (W x)^2 ∂z := integral_nonneg (fun x => sq_nonneg _)
  have hω₀ : 0 ≤ ∫ x, (W x)^2 ∂ω := integral_nonneg (fun x => sq_nonneg _)
  have hCross : cross = (2 / 3) * (∫ x, (W x)^2 ∂z) := by linarith
  have hz : (∫ x, (W x)^2 ∂z) = 0 := by
    by_contra hne
    have hprod : 0 < n * (∫ x, (W x)^2 ∂z) := mul_pos hn (lt_of_le_of_ne hz₀ (Ne.symm hne))
    rw [hCross] at hIntrinsic
    nlinarith only [hprod, hIntrinsic, hω₀]
  have hsq : (fun x => (W x)^2) =ᵐ[z] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (W x)) hW2).mp hz
  have hzero : W =ᵐ[z] 0 := by
    filter_upwards [hsq] with x hx
    exact eq_zero_of_pow_eq_zero hx
  refine ⟨hz, hzero, ?_⟩
  have hfour : (fun x => (W x)^4) =ᵐ[z] (0 : X → ℝ) := by
    filter_upwards [hzero] with x hx
    change W x = 0 at hx
    simp [hx]
  rw [integral_congr_ae hfour]
  simpa only [Pi.zero_apply] using (integral_zero X ℝ (μ := z))

/-- A real-valued continuous function with constant square is constant on a
connected domain, including the zero-square case. -/
theorem normal_chain_const_of_square_const {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    (W : Y → ℝ) (hW : Continuous W) (hsq : ∀ x y, (W x)^2 = (W y)^2) :
    ∀ x y, W x = W y := by
  intro x y
  by_contra hxy
  have hprod : (W x - W y) * (W x + W y) = 0 := by nlinarith only [hsq x y]
  have hsum : W x + W y = 0 := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hxy)
  have hmid : (0 : ℝ) ∈ uIcc (W x) (W y) := by
    rcases le_total (W x) (W y) with h | h
    · rw [uIcc_of_le h]
      exact ⟨by linarith, by linarith⟩
    · rw [uIcc_comm, uIcc_of_le h]
      exact ⟨by linarith, by linarith⟩
  have hR := (isPreconnected_range hW).ordConnected
  obtain ⟨t, ht⟩ := hR.uIcc_subset (mem_range_self x) (mem_range_self y) hmid
  have hx : W x = 0 := by
    have h := hsq x t
    rw [ht] at h
    simpa using h
  exact hxy (by linarith)

/-- The zero mean then fixes the constant at zero, as in the normalized
bulk limit in the normal chain. -/
theorem normal_chain_zero_of_square_const_and_mean [TopologicalSpace X] [PreconnectedSpace X]
    (W : X → ℝ) (hW : Continuous W) (hsq : ∀ x y, (W x)^2 = (W y)^2)
    (τ : Measure X) (hτ : τ univ = 1) (hMean : (∫ x, W x ∂τ) = 0) :
    ∀ x, W x = 0 := by
  intro x
  have hfun : W = fun _ => W x := funext fun y => normal_chain_const_of_square_const W hW hsq y x
  rw [hfun, integral_const, measureReal_def, hτ, ENNReal.toReal_one, one_smul] at hMean
  exact hMean


/-- The boundary Cauchy--Schwarz bound uses the literal density a² dτ.
The first factor is the square root of the moving, positive-measure test,
rather than an abstract error parameter. -/
theorem normal_chain_boundary_cauchy (τ : Measure X) (a b q : X → ℝ)
    (ha : Measurable a) (haL : MemLp a 2 τ) (hbL : MemLp b 2 τ)
    (hq : Measurable q) (C : ℝ) (hC : ∀ x, |q x| ≤ C) :
    |∫ x, q x * a x * b x ∂τ| ≤
      Real.sqrt (∫ x, (q x)^2 ∂τ.withDensity (fun x => ENNReal.ofReal ((a x)^2))) *
        Real.sqrt (∫ x, (b x)^2 ∂τ) := by
  let f : X → ℝ := fun x => q x * a x
  have hqL : MemLp q ∞ τ := memLp_top_of_bound hq.aestronglyMeasurable C <|
    ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hC x)
  have hfL : MemLp f 2 τ := hqL.fun_mul haL
  have hfL' : MemLp f (ENNReal.ofReal (2 : ℝ)) τ := by simpa using hfL
  have hbL' : MemLp b (ENNReal.ofReal (2 : ℝ)) τ := by simpa using hbL
  have hCS := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hfL' hbL'
  have hCS' :
      (∫ x, |f x| * |b x| ∂τ) ≤ (Real.sqrt (∫ x, (f x)^2 ∂τ)) * Real.sqrt (∫ x, (b x)^2 ∂τ) := by
    simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] using hCS
  have hDensity :
      (∫ x, (q x)^2 ∂τ.withDensity (fun x => ENNReal.ofReal ((a x)^2))) =
        ∫ x, (f x)^2 ∂τ := by
    rw [integral_withDensity_eq_integral_toReal_smul
      ((ha.pow_const 2).ennreal_ofReal) (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
    dsimp [f]
    ring
  rw [hDensity]
  have habs := norm_integral_le_integral_norm (μ := τ) (fun x => f x * b x)
  have habs' : |∫ x, q x * a x * b x ∂τ| ≤ ∫ x, |f x| * |b x| ∂τ := by
    simpa only [Real.norm_eq_abs, abs_mul, f] using habs
  exact habs'.trans hCS'

/-- Once the boundary square moment is zero, the second truncated-cubic
test annihilates the bulk square moment. The boundary error is obtained
from the actual density and the adjacent trace's (L^2) bound. -/
theorem normal_chain_zero_bulk_moment [TopologicalSpace X] [OpensMeasurableSpace X]
    (η τ : ℕ → Measure X) (ηlim zlim : Measure X)
    (Mη Mz : ℝ≥0∞) (hMη : Mη ≠ ∞) (hMz : Mz ≠ ∞)
    (hη : ∀ i, η i univ ≤ Mη)
    (a b : ℕ → X → ℝ) (ha : ∀ i, Measurable (a i))
    (haL : ∀ i, MemLp (a i) 2 (τ i)) (hbL : ∀ i, MemLp (b i) 2 (τ i))
    (L : ℝ) (hL : ∀ i, Real.sqrt (∫ x, (b i x)^2 ∂τ i) ≤ L)
    (hz : ∀ i, ((τ i).withDensity (fun x => ENNReal.ofReal ((a i x)^2))) univ ≤ Mz)
    (hWeakη : NormalChainWeakMeasure η ηlim)
    (hWeakz : NormalChainWeakMeasure
      (fun i => (τ i).withDensity (fun x => ENNReal.ofReal ((a i x)^2))) zlim)
    (w : ℕ → X → ℝ) (W : X → ℝ) (hw : ∀ i, Measurable (w i)) (hW : Continuous W)
    (hMoveη : MovingInMeasure η w W)
    (hMovez : MovingInMeasure (fun i => (τ i).withDensity
      (fun x => ENNReal.ofReal ((a i x)^2))) w W)
    (R : ℝ) (hWBound : ∀ x, |W x| ≤ R) (hZero : W =ᵐ[zlim] 0)
    (P Q : ℝ → ℝ) (hP : Continuous P) (hQ : Continuous Q)
    (CP CQ : ℝ) (hPBound : ∀ y, |P y| ≤ CP) (hQBound : ∀ y, |Q y| ≤ CQ)
    (hPMatch : ∀ x, P (W x) = 3 * (W x)^2) (hQMatch : ∀ x, Q (W x) = (W x)^2)
    (hFinite : ∀ i, (∫ x, P (w i x) ∂η i) = ∫ x, Q (w i x) * a i x * b i x ∂τ i) :
    (∫ x, (W x)^2 ∂ηlim) = 0 := by
  let z (i : ℕ) := (τ i).withDensity (fun x => ENNReal.ofReal ((a i x)^2))
  let J (i : ℕ) := ∫ x, Q (w i x) * a i x * b i x ∂τ i
  have hQ2Bound (x : ℝ) : |(Q x)^2| ≤ CQ^2 := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (Q x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hQBound x) _
  have hZ := normal_chain_moving_positive_limit z zlim Mz hMz hz hWeakz
    w W hw hW hMovez R hWBound (fun y => (Q y)^2) (hQ.pow 2) (CQ^2) hQ2Bound
  have hZeroQ : (fun x => (Q (W x))^2) =ᵐ[zlim] (0 : X → ℝ) := by
    filter_upwards [hZero] with x hx
    change W x = 0 at hx
    rw [hQMatch x, hx]
    norm_num
  rw [integral_congr_ae hZeroQ] at hZ
  have hZ' : Tendsto (fun i => ∫ x, (Q (w i x))^2 ∂z i) atTop (𝓝 0) := by
    simpa only [Pi.zero_apply, integral_zero] using hZ
  have hSqrt := (Real.continuous_sqrt.tendsto 0).comp hZ'
  have hboundlim : Tendsto (fun i => Real.sqrt (∫ x, (Q (w i x))^2 ∂z i) * L) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, zero_mul] using hSqrt.mul tendsto_const_nhds
  have hJ : Tendsto J atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hboundlim
    rw [Real.norm_eq_abs]
    refine (normal_chain_boundary_cauchy (τ i) (a i) (b i) (fun x => Q (w i x))
      (ha i) (haL i) (hbL i) (hQ.measurable.comp (hw i)) CQ (fun x => hQBound (w i x))).trans ?_
    exact mul_le_mul_of_nonneg_left (hL i) (Real.sqrt_nonneg _)
  have hBulk := normal_chain_moving_positive_limit η ηlim Mη hMη hη hWeakη
    w W hw hW hMoveη R hWBound P hP CP hPBound
  have heq := tendsto_nhds_unique_of_forall hBulk hJ hFinite
  simp_rw [hPMatch] at heq
  rw [integral_const_mul] at heq
  linarith

/-- The measure domination from weak lower semicontinuity transfers the
vanishing bulk moment to the actual lower gradient-energy measure. -/
theorem normal_chain_zero_dominated_moment (ν η : Measure X) (hDom : ν ≤ η)
    (W : X → ℝ) (hInt : Integrable (fun x => (W x)^2) η)
    (hZero : (∫ x, (W x)^2 ∂η) = 0) :
    (∫ x, (W x)^2 ∂ν) = 0 := by
  have hle := integral_mono_measure hDom (ae_of_all _ (fun x => sq_nonneg (W x))) hInt
  exact le_antisymm (hle.trans_eq hZero) (integral_nonneg (fun x => sq_nonneg _))


/-- If the limiting energy measure dominates the squared gradient density,
the zero bulk moment annihilates the actual product of the function with
the gradient almost everywhere. -/
theorem normal_chain_weighted_gradient_zero {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (volume η : Measure X) (W : X → ℝ) (g : X → H)
    (hg : Measurable (fun x => ‖g x‖))
    (hDom : volume.withDensity (fun x => ENNReal.ofReal (‖g x‖^2)) ≤ η)
    (hInt : Integrable (fun x => (W x)^2) η)
    (hZero : (∫ x, (W x)^2 ∂η) = 0) :
    ∀ᵐ x ∂volume, W x • g x = 0 := by
  let density (x : X) := ENNReal.ofReal (‖g x‖^2)
  have hdm : Measurable density := (hg.pow_const 2).ennreal_ofReal
  have hdf : ∀ᵐ x ∂volume, density x < ∞ := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have hWeighted := normal_chain_zero_dominated_moment (volume.withDensity density) η hDom
    W hInt hZero
  rw [integral_withDensity_eq_integral_toReal_smul hdm hdf] at hWeighted
  have hInt' := (integrable_withDensity_iff hdm hdf).mp (hInt.mono_measure hDom)
  have hReal (x : X) : (density x).toReal • (W x)^2 = (W x * ‖g x‖)^2 := by
    dsimp [density]
    rw [ENNReal.toReal_ofReal (sq_nonneg _), mul_pow, mul_comm]
  have hIeq : (fun x => (W x)^2 * (density x).toReal) = fun x => (W x * ‖g x‖)^2 :=
    funext fun x => (mul_comm _ _).trans (hReal x)
  simp_rw [hReal] at hWeighted
  rw [hIeq] at hInt'
  have hProd := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (W x * ‖g x‖)) hInt').mp
    hWeighted
  filter_upwards [hProd] with x hx
  change (W x * ‖g x‖)^2 = 0 at hx
  have hx' : W x * ‖g x‖ = 0 := sq_eq_zero_iff.mp hx
  apply norm_eq_zero.mp
  rw [norm_smul, Real.norm_eq_abs, ← abs_of_nonneg (norm_nonneg (g x)), ← abs_mul, hx', abs_zero]

end YauGap.Spectral
