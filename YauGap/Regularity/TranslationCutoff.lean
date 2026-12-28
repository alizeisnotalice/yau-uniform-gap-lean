module

public import YauGap.Regularity.Family
public import YauGap.Regularity.Fourier
public import YauGap.Regularity.TranslationExtension
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

@[expose] public noncomputable section

open scoped ContDiff MeasureTheory Topology
open Filter Function MeasureTheory Metric Set

namespace YauGap.Regularity

variable {n : ℕ} {K U : Set (E n)}

/-- A locally translated `L²` family on a compact region gives a smooth representative in
a smaller neighborhood. The scalar family may be known to agree with translation only on `U`. -/
theorem exists_local_smooth_ae_of_contDiffAt_translationFamily
    (hK : IsCompact K) (hU : IsOpen U) (hUK : U ⊆ K) {x₀ : E n} (hx₀ : x₀ ∈ U)
    {u : E n → ℝ} {F : E n → Lp ℝ 2 (coordinateVolume K)}
    (hF : ContDiffAt ℝ ∞ F 0)
    (htrans : ∀ᶠ h in 𝓝 (0 : E n),
      ∀ᵐ x : K ∂coordinateVolume K, x.val ∈ U → F h x = u (x.val + h)) :
    ∃ V : Set (E n), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      ∃ f : E n → ℝ, ContDiff ℝ ∞ f ∧ u =ᵐ[volume.restrict V] f := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : IsFiniteMeasure (coordinateVolume K) := by
    constructor
    rw [coordinateVolume, comap_subtypeVal_apply hK.measurableSet, image_univ, Subtype.range_coe]
    exact hK.measure_lt_top
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx₀)
  let b : ContDiffBump x₀ :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hsupport (h : E n) (hh : h ∈ ball (0 : E n) (r / 2)) (x : E n)
      (hbx : b (x + h) ≠ 0) : x ∈ U := by
    have hs : x + h ∈ Function.support b := hbx
    rw [b.support_eq] at hs
    change x + h ∈ ball x₀ (r / 2) at hs
    apply hball
    apply mem_ball.mpr
    have ht := dist_triangle x (x + h) x₀
    have he : dist x (x + h) = ‖h‖ := by
      rw [dist_eq_norm, show x - (x + h) = -h by abel, norm_neg]
    rw [he] at ht
    exact ht.trans_lt (by linarith [mem_ball_zero_iff.mp hh, mem_ball.mp hs])
  let β : E n × E n → ℝ := fun p => b (p.2 + p.1)
  have hβ : ContDiff ℝ ∞ β := b.contDiff.comp (contDiff_snd.add contDiff_fst)
  let a : E n → C(K, ℝ) := family K β
  have ha : ContDiffAt ℝ ∞ a 0 :=
    (smooth_family (K := K) isOpen_univ (fun _ _ _ _ => hβ.contDiffAt)).contDiffAt univ_mem
  let A : C(K, ℝ) →L[ℝ] Lp ℝ ⊤ (coordinateVolume K) :=
    ContinuousMap.toLp ⊤ (coordinateVolume K) ℝ
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let C := B.holderL (coordinateVolume K) ⊤ 2 2
  let v (h : E n) : Lp ℝ 2 (coordinateVolume K) := C (A (a h)) (F h)
  have hv : ContDiffAt ℝ ∞ v 0 :=
    (C.contDiff.contDiffAt.comp 0 (A.contDiff.contDiffAt.comp 0 ha)).clm_apply hF
  have hv_ae (h : E n) : (v h : K → ℝ) =ᵐ[coordinateVolume K]
      fun x => b (x.val + h) * F h x := by
    filter_upwards [B.coeFn_holder (r := 2) (A (a h)) (F h),
      ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := ⊤) (coordinateVolume K) (a h)] with x hx hx'
    change v h x = _ at hx
    change A (a h) x = a h x at hx'
    rw [hx, hx', family_apply (fun _ _ => hβ.continuous.continuousAt)]
    rfl
  let e := l2ExtendByZero hK.measurableSet
  let G (h : E n) := e (v h)
  have hGs : ContDiffAt ℝ ∞ G 0 := e.toContinuousLinearMap.contDiff.contDiffAt.comp 0 hv
  have hG : ∀ᶠ h in 𝓝 (0 : E n), (G h : E n → ℝ) =ᵐ[volume]
      fun x => b (x + h) * u (x + h) := by
    filter_upwards [ball_mem_nhds (0 : E n) (half_pos hr), htrans] with h hh htr
    filter_upwards [l2ExtendByZero_ae_mem hK.measurableSet (v h),
      l2ExtendByZero_ae_notMem hK.measurableSet (v h),
      (ae_coordinateVolume_iff hK.measurableSet).mp (hv_ae h),
      (ae_coordinateVolume_iff hK.measurableSet).mp htr] with x hGmem hGzero hV hT
    by_cases hz : b (x + h) = 0
    · rw [hz, zero_mul]
      by_cases hx : x ∈ K
      · rw [hGmem hx, hV hx, hz, zero_mul]
      · exact hGzero hx
    · have hxU := hsupport h hh x hz
      have hx := hUK hxU
      rw [hGmem hx, hV hx, hT hx hxU]
  have hG0 : (G 0 : E n → ℝ) =ᵐ[volume] fun x => b x * u x := by
    simpa only [add_zero] using hG.self_of_nhds
  have hOrbit : (fun h => l2Translation h (G 0)) =ᶠ[𝓝 (0 : E n)] G := by
    filter_upwards [hG] with h hh
    apply Lp.ext
    exact (l2Translation_ae h (G 0)).trans
      (((measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hG0).trans hh.symm)
  have hGK : ∃ S : Set (E n), IsCompact S ∧ ∀ᵐ x ∂volume, x ∉ S → G 0 x = 0 :=
    ⟨K, hK, l2ExtendByZero_ae_notMem hK.measurableSet (v 0)⟩
  obtain ⟨f, hf, hEq⟩ := exists_smooth_ae_of_contDiffAt_l2Translation hGK
    (hGs.congr_of_eventuallyEq hOrbit)
  refine ⟨ball x₀ (r / 4), isOpen_ball, mem_ball_self (by positivity), ?_, f, hf, ?_⟩
  · exact (ball_subset_ball (by linarith)).trans hball
  · rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
    filter_upwards [hG0, hEq] with x h0 heq hx
    rw [← heq, h0, b.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul]

end YauGap.Regularity
