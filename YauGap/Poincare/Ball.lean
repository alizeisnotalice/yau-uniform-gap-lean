module

public import YauGap.Definitions
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Euclidean ball Poincaré estimate

The average square difference of two sampled values is bounded directly by
the integral of the squared gradient. On each half of a segment we change
variables using the endpoint with the larger coefficient. This keeps the
Jacobian bounded below by the inverse of two to the dimension. -/

@[expose] public noncomputable section

namespace YauGap.Poincare

open Metric MeasureTheory Set Function AffineMap
open scoped ContDiff ENNReal Pointwise

variable {n : ℕ} {x y z : E n} {r : ℝ} {U : Set (E n)}

/-- Comparison of a line integral with an energy integral on the same segment. -/
theorem segment_oscillation_le (hU : IsOpen U) (hball : closedBall x r ⊆ U)
    (g : E n → ℝ) (hg : ContDiffOn ℝ 1 g U)
    (hy : y ∈ closedBall x r) (hz : z ∈ closedBall x r) :
    (g y - g z)^2 ≤ 4 * r^2 *
      ∫ t in Icc (0 : ℝ) 1, ‖fderiv ℝ g (lineMap y z t)‖^2 := by
  let L : ℝ → E n := lineMap y z
  let h (t : ℝ) := fderiv ℝ g (L t) (z - y)
  let H (t : ℝ) := ‖fderiv ℝ g (L t)‖^2
  have hmap : MapsTo L (Icc 0 1) U := by
    intro t ht
    apply hball
    rw [show L t = (1-t) • y + t • z from lineMap_apply_module y z t]
    exact (convex_closedBall x r) hy hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hL : Continuous L := (lineMap y z : ℝ →ᵃ[ℝ] E n).continuous_of_finiteDimensional
  have hd : ContinuousOn (fun t => fderiv ℝ g (L t)) (Icc 0 1) :=
    (hg.continuousOn_fderiv_of_isOpen hU le_rfl).comp hL.continuousOn hmap
  have hh : ContinuousOn h (Icc 0 1) := hd.clm_apply continuousOn_const
  have hH : ContinuousOn H (Icc 0 1) := hd.norm.pow 2
  have heq : (∫ t in Icc (0 : ℝ) 1, h t) = g z - g y := by
    have hD : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (g ∘ L) (h t) t := by
      rw [uIcc_of_le zero_le_one]
      intro t ht
      exact ((hg.contDiffAt (hU.mem_nhds (hmap ht))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        t (hasDerivAt_lineMap (a := y) (b := z))
    have hI : IntervalIntegrable h volume 0 1 :=
      ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hD hI]
    simp [L]
  let : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Icc 0 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  have hJ : (∫ t in Icc (0 : ℝ) 1, h t)^2 ≤ ∫ t in Icc (0 : ℝ) 1, h t^2 :=
    (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le (continuous_pow 2).continuousOn
      isClosed_univ (Filter.Eventually.of_forall fun _ => mem_univ _)
      (hh.integrableOn_compact isCompact_Icc) ((hh.pow 2).integrableOn_compact isCompact_Icc)
  rw [heq, ← neg_sub (g y) (g z)] at hJ
  rw [neg_sq] at hJ
  refine hJ.trans ?_
  rw [← integral_const_mul]
  apply setIntegral_mono_on ((hh.pow 2).integrableOn_compact isCompact_Icc)
    ((continuousOn_const.mul hH).integrableOn_compact isCompact_Icc) measurableSet_Icc
  intro t _
  have hlen : ‖z-y‖ ≤ 2 * r := by
    rw [← dist_eq_norm, two_mul]
    exact (dist_triangle z x y).trans (add_le_add (mem_closedBall.mp hz)
      (mem_closedBall'.mp hy))
  have hh' : |h t| ≤ ‖fderiv ℝ g (L t)‖ * (2*r) :=
    ((fderiv ℝ g (L t)).le_opNorm (z-y)).trans (mul_le_mul_of_nonneg_left hlen (norm_nonneg _))
  calc
    h t ^ 2 = |h t| ^ 2 := (sq_abs _).symm
    _ ≤ (‖fderiv ℝ g (L t)‖ * (2*r)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hh' 2
    _ = 4 * r^2 * ‖fderiv ℝ g (lineMap y z t)‖ ^ 2 := by unfold L; ring

/-- A translated dilation with expansion factor at least one half maps the
domain into itself at a cost of at most two to the dimension. -/
theorem affine_integral_le {s : Set (E n)} {H : E n → ℝ}
    (hi : IntegrableOn H s volume) (hn : ∀ p, 0 ≤ H p)
    (a : E n) {t : ℝ} (ht : 1 / 2 ≤ t) (hmap : MapsTo (fun u => t • u + a) s s) :
    (∫ u in s, H (t • u + a)) ≤ 2 ^ n * ∫ u in s, H u := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hmap' : (fun u => u + a) '' (t • s) ⊆ s := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact hmap hu
  have hp : MeasurePreserving (fun u => u + a) (volume : Measure (E n)) volume :=
    ⟨measurable_id.add measurable_const, map_add_right_eq_self _ _⟩
  have hm : MeasurableEmbedding (fun u => u + a) :=
    (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding
  have hscale : (t^n)⁻¹ ≤ (2 : ℝ)^n := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr ht0.le) ((inv_le_iff_one_le_mul₀ ht0).mpr
      (by linarith)) _
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun z => H (z+a)) s ht0,
    smul_eq_mul, finrank_euclideanSpace_fin, ← hp.setIntegral_image_emb hm H (t • s)]
  exact mul_le_mul hscale
    (setIntegral_mono_set hi (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall hmap'))
    (integral_nonneg hn) (by positivity)

/-- Occupation of a fixed ball at any time along a segment. -/
theorem pair_integral_le {H : E n → ℝ}
    (hi : IntegrableOn H (ball x r) volume) (hn : ∀ p, 0 ≤ H p)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (htI : Integrable (fun p : E n × E n => H (lineMap p.1 p.2 t))
      ((volume.restrict (ball x r)).prod (volume.restrict (ball x r)))) :
    (∫ p : E n × E n, H (lineMap p.1 p.2 t)
      ∂(volume.restrict (ball x r)).prod (volume.restrict (ball x r))) ≤
        volume.real (ball x r) * (2 ^ n * ∫ u in ball x r, H u) := by
  let : IsFiniteMeasure (volume.restrict (ball x r)) :=
    isFiniteMeasure_restrict.mpr isBounded_ball.measure_lt_top.ne
  have hmap (u v : E n) (hu : u ∈ ball x r) (hv : v ∈ ball x r) :
      (1-t) • u + t • v ∈ ball x r :=
    (convex_ball x r) hu hv (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rw [← smul_eq_mul, ← setIntegral_const]
  rcases le_total (1 / 2) t with ht' | ht'
  · rw [integral_prod _ htI]
    apply integral_mono_ae htI.integral_prod_left (integrable_const _)
    filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
    simp only [lineMap_apply_module]
    simpa only [add_comm (t • _) ((1-t) • u)] using
      affine_integral_le hi hn ((1-t) • u) ht' (fun _ hv => by
        dsimp only
        rw [add_comm]
        exact hmap _ _ hu hv)
  · rw [integral_prod_symm _ htI]
    apply integral_mono_ae htI.integral_prod_right (integrable_const _)
    filter_upwards [ae_restrict_mem measurableSet_ball] with v hv
    simp only [lineMap_apply_module]
    exact affine_integral_le hi hn (t • v) (show 1/2 ≤ 1-t by linarith)
      (fun _ hu => hmap _ _ hu hv)

/-- Local variance estimate before chart transfer. The coefficient is explicit
so the same bound can be used for an arbitrarily fine family of subballs. -/
theorem ball_oscillation_le (_hr : 0 < r) (hU : IsOpen U) (hball : closedBall x r ⊆ U)
    (g : E n → ℝ) (hg : ContDiffOn ℝ 1 g U) :
    (∫ y in ball x r, ∫ z in ball x r, (g y - g z)^2 ∂volume ∂volume) ≤
      (4 * (2:ℝ)^n * r^2 * volume.real (ball x r)) *
        ∫ y in ball x r, ‖fderiv ℝ g y‖^2 ∂volume := by
  let B := ball x r
  let K := closedBall x r
  let I := Icc (0 : ℝ) 1
  let μB : Measure (E n) := volume.restrict B
  let ρ : Measure ℝ := volume.restrict I
  let η := μB.prod μB
  let : IsFiniteMeasure μB := isFiniteMeasure_restrict.mpr isBounded_ball.measure_lt_top.ne
  let : IsProbabilityMeasure ρ := ⟨by simp [ρ, I, Real.volume_Icc]⟩
  let H (u : E n) := ‖fderiv ℝ g u‖^2
  let P (p : E n × E n) := (g p.1 - g p.2)^2
  let L (q : (E n × E n) × ℝ) := lineMap q.1.1 q.1.2 q.2
  let G (p : E n × E n) (t : ℝ) := H (lineMap p.1 p.2 t)
  have hBK : B ⊆ K := ball_subset_closedBall
  have hK : IsCompact K := isCompact_closedBall x r
  have hgc := hg.continuousOn.mono hball
  have hH : ContinuousOn H K :=
    (((hg.continuousOn_fderiv_of_isOpen hU le_rfl).mono hball).norm.pow 2)
  have hHI : IntegrableOn H B volume := (hH.integrableOn_compact hK).mono_set hBK
  have hPI : Integrable P η := by
    have hPC : ContinuousOn P (K ×ˢ K) :=
      ((hgc.comp continuous_fst.continuousOn (show MapsTo Prod.fst (K ×ˢ K) K from fun _ hp => hp.1)).sub
        (hgc.comp continuous_snd.continuousOn (show MapsTo Prod.snd (K ×ˢ K) K from fun _ hp => hp.2))).pow 2
    dsimp only [η, μB]
    rw [Measure.prod_restrict]
    exact (hPC.integrableOn_compact (hK.prod hK)).mono_set (prod_mono hBK hBK)
  have hGI : Integrable (uncurry G) (η.prod ρ) := by
    have hLC : Continuous L := by
      simp only [L, lineMap_apply_module]
      fun_prop
    have hLM : MapsTo L ((K ×ˢ K) ×ˢ I) K := by
      rintro ⟨⟨y, z⟩, t⟩ ⟨⟨hy, hz⟩, ht⟩
      simp only [L, lineMap_apply_module]
      exact (convex_closedBall x r) hy hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hGC : ContinuousOn (uncurry G) ((K ×ˢ K) ×ˢ I) := hH.comp hLC.continuousOn hLM
    dsimp only [η, μB, ρ]
    rw [Measure.prod_restrict, Measure.prod_restrict]
    exact (hGC.integrableOn_compact ((hK.prod hK).prod isCompact_Icc)).mono_set
      (prod_mono (prod_mono hBK hBK) (Subset.refl I))
  have hmem : ∀ᵐ p : E n × E n ∂η, p ∈ B ×ˢ B := by
    dsimp only [η, μB]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)
  let C := volume.real B * (2 ^ n * ∫ u in B, H u)
  have ht : (∫ t, ∫ p, G p t ∂η ∂ρ) ≤ C := by
    refine (integral_mono_ae hGI.integral_prod_right (integrable_const C) ?_).trans_eq ?_
    · have hI : ∀ᵐ t ∂ρ, t ∈ I := ae_restrict_mem measurableSet_Icc
      filter_upwards [hI, hGI.prod_left_ae] with t ht htI
      exact pair_integral_le hHI (fun _ => sq_nonneg _) ht htI
    · simp
  calc
    _ = ∫ p, P p ∂η := (integral_prod _ hPI).symm
    _ ≤ ∫ p, 4 * r^2 * ∫ t, G p t ∂ρ ∂η := by
      apply integral_mono_ae hPI (hGI.integral_prod_left.const_mul _)
      filter_upwards [hmem] with p hp
      exact segment_oscillation_le hU hball g hg (hBK hp.1) (hBK hp.2)
    _ = 4 * r^2 * ∫ t, ∫ p, G p t ∂η ∂ρ := by
      rw [integral_const_mul, integral_integral_swap hGI]
    _ ≤ 4 * r^2 * C := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by unfold C B H; ring

end YauGap.Poincare
