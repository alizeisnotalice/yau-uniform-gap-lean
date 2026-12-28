module

public import YauGap.Limit.DistributionConcave
public import YauGap.Limit.CoordinateBlowup

/-! # The local contradiction from a positive distributional Hessian measure -/

@[expose] public noncomputable section

namespace YauGap.Limit

open MeasureTheory Filter Set Function
open scoped ENNReal Laplacian MeasureTheory ContDiff Topology

variable {n : ℕ}
local notation "Eucl[" n "]" => EuclideanSpace ℝ (Fin (n + 1))

private theorem integrable_mul_of_local_continuity {D : Set Eucl[n]} {w g : Eucl[n] → ℝ}
    (hw : ContinuousOn w D) (hg : Continuous g) {K : Set Eucl[n]} (hK : IsCompact K)
    (hKD : K ⊆ D) (hzero : ∀ x ∉ K, g x = 0) {ν : Measure Eucl[n]} [IsLocallyFiniteMeasure ν] :
    Integrable (fun x => w x * g x) ν :=
  (((hw.mono hKD).mul hg.continuousOn).integrableOn_compact hK).integrable_of_forall_notMem_eq_zero
    (fun x hx => by
      change w x * g x = 0
      rw [hzero x hx, mul_zero])

/-- Summing the coordinate distributional identities recovers the real weak
Laplacian trace on the open set where the trace measure is identified. -/
theorem trace_test_of_distributional_hessian {D : Set Eucl[n]}
    {w V : Eucl[n] → ℝ} (hw : ContinuousOn w D) (hVc : ContinuousOn V D) (hVm : Measurable V)
    (μ : Measure Eucl[n]) [IsLocallyFiniteMeasure μ]
    (A : Eucl[n] → Measure Eucl[n])
    (hA : ∀ (v : Eucl[n]) (φ : Eucl[n] → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ D → (∀ x, 0 ≤ φ x) →
      (∫ x, w x * iteratedFDeriv ℝ 2 φ x ![v, v]) = -(∫ x, φ x ∂A v))
    (htr : (∑ i, A (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)).restrict D =
      (μ.withDensity (fun x => ENNReal.ofReal (V x))).restrict D)
    {φ : Eucl[n] → ℝ} (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hs : tsupport φ ⊆ D) (hpos : ∀ x, 0 ≤ φ x) (hVpos : ∀ x ∈ tsupport φ, 0 ≤ V x) :
    (∫ x, V x * φ x ∂μ) = -(∫ x, w x * (Δ φ) x) := by
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let ν := μ.withDensity (fun x => ENNReal.ofReal (V x))
  let σ : Measure Eucl[n] := ∑ i, A (e i)
  have hφz (x : Eucl[n]) (hx : x ∉ tsupport φ) : φ x = 0 :=
    notMem_support.mp (fun h => hx (subset_closure h))
  have hφz' (x : Eucl[n]) (hx : x ∉ D) : φ x = 0 :=
    hφz x (fun h => hx (hs h))
  have hVmeas : Measurable (fun x => ENNReal.ofReal (V x)) := hVm.ennreal_ofReal
  have hVfin : ∀ᵐ x ∂μ, ENNReal.ofReal (V x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hVe : (fun x => (ENNReal.ofReal (V x)).toReal • φ x) =ᵐ[μ] fun x => V x * φ x := by
    filter_upwards with x
    by_cases hx : x ∈ tsupport φ
    · rw [ENNReal.toReal_ofReal (hVpos x hx), smul_eq_mul]
    · simp [hφz x hx]
  have hνi : Integrable φ ν :=
    (integrable_withDensity_iff_integrable_smul' hVmeas hVfin).2
      ((integrable_mul_of_local_continuity hVc hφ.continuous hcφ hs hφz).congr hVe.symm)
  have htr' : σ.restrict D = ν.restrict D := htr
  have hσi : Integrable φ σ := by
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := D) ?_ hφz'
    rw [IntegrableOn, htr']
    exact hνi.integrableOn
  have hpart (i : Fin (n + 1)) : Integrable φ (A (e i)) :=
    (integrable_finsetSum_measure (μ := fun j => A (e j)) (s := Finset.univ)).mp
      hσi i (Finset.mem_univ i)
  have hnum : (∫ x, V x * φ x ∂μ) = ∫ x, φ x ∂σ := calc
    _ = ∫ x, φ x ∂ν := by
      change _ = ∫ x, φ x ∂μ.withDensity (fun x => ENNReal.ofReal (V x))
      rw [integral_withDensity_eq_integral_toReal_smul hVmeas hVfin]
      exact integral_congr_ae hVe.symm
    _ = ∫ x in D, φ x ∂ν :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hφz').symm
    _ = ∫ x in D, φ x ∂σ := by rw [htr']
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hφz'
  have hi (i : Fin (n + 1)) :
      Integrable (fun x => w x * iteratedFDeriv ℝ 2 φ x ![e i, e i]) := by
    have hC : Continuous (fun x => iteratedFDeriv ℝ 2 φ x ![e i, e i]) := by
      have h := hφ.continuous_iteratedFDeriv (m := 2) (by simp)
      fun_prop
    apply integrable_mul_of_local_continuity hw hC hcφ hs
    intro x hx
    have hx0 : iteratedFDeriv ℝ 2 φ x = 0 :=
      notMem_support.mp fun h => hx (support_iteratedFDeriv_subset 2 h)
    simp [hx0]
  rw [hnum, show σ = ∑ i, A (e i) from rfl, integral_finsetSum_measure (fun i _ => hpart i),
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ e]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (neg_eq_iff_eq_neg.mpr (hA (e i) φ hφ hcφ hs hpos)).symm

/-- Euclidean local contradiction with the directional measures of the
nonpositive Hessian and their trace. Both concavity and the coordinate
action identity are obtained from these distributional tests. -/
theorem no_local_euclidean_blowup_of_distributional_hessian
    {U D K : Set Eucl[n]} (hU : IsOpen U) (hD : IsOpen D) (hDc : Convex ℝ D) (hUD : U ⊆ D)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (μ : Measure Eucl[n]) [Measure.Regular μ] (μi : ℕ → Measure Eucl[n])
    (hweak : LocalWeak D μi μ) (m : ℝ≥0∞) (hm : 0 < m)
    (hmass : ∀ᶠ i in atTop, m ≤ μi i K)
    (w : Eucl[n] → ℝ) (hwc : ContinuousOn w D) (hwm : Measurable w)
    (wi : ℕ → Eucl[n] → ℝ) (hw : TendstoUniformlyOn wi w atTop D)
    (r e : ℕ → ℝ) (hr : ∀ k, 0 < r k) (he : ∀ k, 0 < e k)
    (hr0 : Tendsto r atTop (𝓝 0)) (he0 : Tendsto e atTop (𝓝 0))
    (A : ℕ → ℕ → Set Eucl[n])
    (hbad : ∀ k, ∀ᶠ i in atTop, Exc U D (wi i) (r k) (e k * r k) ≤ᵐ[μi i] A i k)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (C : ℝ≥0∞) (hCfin : C ≠ ⊤)
    (hC : ∀ᶠ i in atTop, (∑ k ∈ Finset.range (N i), μi i (A i k)) ≤ C)
    (V : Eucl[n] → ℝ) (hVm : Measurable V) (hVc : ContinuousOn V D)
    (hV : ∀ x ∈ U, 1 / 2 ≤ V x)
    (H : Eucl[n] → Measure Eucl[n])
    (hH : ∀ (v : Eucl[n]) (φ : Eucl[n] → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ D → (∀ x, 0 ≤ φ x) →
      (∫ x, w x * iteratedFDeriv ℝ 2 φ x ![v, v]) = -(∫ x, φ x ∂H v))
    (htr : (∑ i, H (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)).restrict D =
      (μ.withDensity (fun x => ENNReal.ofReal (V x))).restrict D) : False := by
  have hc : ConcaveOn ℝ D w := by
    apply concaveOn_of_distribution_second_nonpos (μ := volume) hD hDc hwc
    intro v φ hφ hcs hs hpos
    rw [hH v φ hφ hcs hs hpos]
    exact neg_nonpos.mpr (integral_nonneg hpos)
  refine no_local_euclidean_blowup hU hD hUD hK hKU μ μi hweak m hm hmass w hc hwm wi hw
    r e hr he hr0 he0 A hbad N hN C hCfin hC V hVm hVc hV ?_
  intro φ hφ hcs hs hpos
  exact trace_test_of_distributional_hessian hwc hVc hVm μ H hH htr
    hφ hcs (hs.trans hUD) (fun x => (hpos x).1)
    (fun x hx => (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hV x (hs hx)))

end YauGap.Limit
