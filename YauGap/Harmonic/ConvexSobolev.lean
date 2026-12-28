module

public import YauGap.Definitions
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # A high-order Taylor estimate on a compact convex Euclidean set -/

@[expose] public noncomputable section

open scoped BigOperators ContDiff ENNReal MeasureTheory Pointwise Topology
open Filter Function MeasureTheory Set Metric

namespace YauGap.Harmonic

variable {n : ℕ} {K : Set (E n)}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private def segmentPoint (x y : E n) (t : ℝ) := y + t • (x-y)

private theorem segmentPoint_eq (x y : E n) (t : ℝ) :
    segmentPoint x y t = (1-t) • y + t • x := by
  simp only [segmentPoint, smul_sub, sub_smul, one_smul]
  abel

private theorem segmentPoint_mem (hK : Convex ℝ K) {x y : E n} (hx : x ∈ K) (hy : y ∈ K)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : segmentPoint x y t ∈ K := by
  rw [segmentPoint_eq]
  exact hK hy hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private theorem inv_factorial_le_one (k : ℕ) : (k.factorial : ℝ)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos k)

private theorem taylor_norm_segment_le {f : E n → F} (hf : ContDiff ℝ ∞ f)
    (m : ℕ) {D : ℝ} (hD : 0 ≤ D) {x y : E n} (hxy : ‖x-y‖ ≤ D) :
    ‖f x‖ ≤ (∑ k ∈ Finset.range (m+1), D^k * ‖iteratedFDeriv ℝ k f y‖) +
      D^(m+1) * ∫ t in Icc (0 : ℝ) 1, (1-t)^m * ‖iteratedFDeriv ℝ (m+1) f (segmentPoint x y t)‖ := by
  let T (k : ℕ) := iteratedFDeriv ℝ k f y (fun _ => x-y)
  let R (t : ℝ) := (1-t)^m • iteratedFDeriv ℝ (m+1) f (segmentPoint x y t) (fun _ => x-y)
  have h := map_add_eq_sum_add_integral_iteratedFDeriv (n := m) (x := y)
    (y := x-y) (fun t _ => (hf.of_le (by simp)).contDiffAt)
  rw [add_sub_cancel, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at h
  change f x = (∑ k ∈ Finset.range (m+1), (k.factorial : ℝ)⁻¹ • T k) +
      (m.factorial : ℝ)⁻¹ • (∫ t in Icc (0 : ℝ) 1, R t) at h
  have hmulti (k : ℕ) (z : E n) :
      ‖iteratedFDeriv ℝ k f z (fun _ => x-y)‖ ≤ D^k * ‖iteratedFDeriv ℝ k f z‖ := by
    have he := (iteratedFDeriv ℝ k f z).le_opNorm (fun _ => x-y)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm] using
      (he.trans (mul_le_mul_of_nonneg_left (show ∏ _ : Fin k, ‖x-y‖ ≤ D^k from by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_pow_left₀ (norm_nonneg _) hxy k) (norm_nonneg _)))
  have hfirst : ‖∑ k ∈ Finset.range (m+1), (k.factorial : ℝ)⁻¹ • T k‖ ≤
      ∑ k ∈ Finset.range (m+1), D^k * ‖iteratedFDeriv ℝ k f y‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_factorial_le_one k)).trans (hmulti k y)
  have hR : Continuous R := by
    have hD' := hf.continuous_iteratedFDeriv (m := m+1) (by simp)
    have hL : Continuous (segmentPoint x y) := by unfold segmentPoint; fun_prop
    exact (by fun_prop : Continuous (fun t : ℝ => (1-t)^m)).smul
      ((hD'.comp hL).eval_const _)
  have hnorm : (∫ t in Icc (0 : ℝ) 1, ‖R t‖) ≤
      D^(m+1) * ∫ t in Icc (0 : ℝ) 1, (1-t)^m * ‖iteratedFDeriv ℝ (m+1) f (segmentPoint x y t)‖ := by
    have hL : Continuous (segmentPoint x y) := by unfold segmentPoint; fun_prop
    have hcont : Continuous (fun t : ℝ => (1-t)^m *
        ‖iteratedFDeriv ℝ (m+1) f (segmentPoint x y t)‖) :=
      (by fun_prop : Continuous (fun t : ℝ => (1-t)^m)).mul
        ((hf.continuous_iteratedFDeriv (m := m+1) (by simp)).comp hL).norm
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hR.norm.continuousOn.integrableOn_compact isCompact_Icc)
      ((hcont.const_mul _).continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
    intro t ht
    rw [show ‖R t‖ = (1-t)^m * ‖iteratedFDeriv ℝ (m+1) f (segmentPoint x y t) (fun _ => x-y)‖
      from by dsimp only [R]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)]]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hmulti (m+1) (segmentPoint x y t))
      (pow_nonneg (sub_nonneg.mpr ht.2) _)
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add hfirst ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact ((mul_le_of_le_one_left (norm_nonneg _) (inv_factorial_le_one m)).trans
    (norm_integral_le_integral_norm _)).trans hnorm

private theorem affine_average_exact_le {H : E n → ℝ}
    (hi : IntegrableOn H K volume) (hn : ∀ p, 0 ≤ H p)
    (a : E n) {t : ℝ} (ht : 0 < t) (hmap : MapsTo (fun u => t • u + a) K K) :
    (∫ u in K, H (t • u + a)) ≤ (t ^ n)⁻¹ * ∫ u in K, H u := by
  have hmap' : (fun u => u + a) '' (t • K) ⊆ K := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact hmap hu
  have hp : MeasurePreserving (fun u => u + a) (volume : Measure (E n)) volume :=
    ⟨measurable_id.add measurable_const, map_add_right_eq_self _ _⟩
  have hm : MeasurableEmbedding (fun u => u + a) :=
    (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun z => H (z+a)) K ht,
    smul_eq_mul, finrank_euclideanSpace_fin, ← hp.setIntegral_image_emb hm H (t • K)]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi (Eventually.of_forall hn) (Eventually.of_forall hmap')) (by positivity)

private theorem weighted_segment_average_le (hK : IsCompact K) (hconv : Convex ℝ K)
    {x : E n} (hx : x ∈ K) {H : E n → ℝ} (hH : Continuous H) (hn : ∀ x, 0 ≤ H x) :
    (∫ y in K, ∫ t in Icc (0 : ℝ) 1, (1-t)^(n+1) * H (segmentPoint x y t)) ≤ ∫ y in K, H y := by
  let B := volume.restrict K
  let I := (volume : Measure ℝ).restrict (Icc 0 1)
  let G (z : E n × ℝ) := (1-z.2)^(n+1) * H (segmentPoint x z.1 z.2)
  have hc : Continuous G := by unfold G segmentPoint; fun_prop
  have hi : Integrable G (B.prod I) := by
    dsimp only [B,I]
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact (hK.prod isCompact_Icc)
  change (∫ y, ∫ t, G (y,t) ∂I ∂B) ≤ ∫ y in K, H y
  rw [← integral_prod _ hi, integral_prod_symm _ hi]
  have hI : I Set.univ = 1 := by simp [I, Real.volume_Icc]
  rw [← show (∫ x : ℝ, (∫ y in K, H y) ∂I) = (∫ y in K, H y) from by
    rw [integral_const, Measure.real, hI, ENNReal.toReal_one, one_smul]]
  apply integral_mono_ae hi.integral_prod_right
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
    change (∫ y in K, (1-t)^(n+1) * H (segmentPoint x y t)) ≤ ∫ y in K, H y
    by_cases ht1 : t = 1
    · subst t
      simp only [sub_self, pow_succ, mul_zero, zero_mul, integral_zero]
      exact integral_nonneg hn
    have ht0 : 0 < 1-t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht1)
    have hmap : MapsTo (fun y => (1-t) • y + t • x) K K := fun y hy => by
      change (1-t) • y + t • x ∈ K
      rw [← segmentPoint_eq]
      exact segmentPoint_mem hconv hx hy ht
    have hbound := affine_average_exact_le (hH.continuousOn.integrableOn_compact hK) hn
      (t • x) ht0 hmap
    simp only [segmentPoint_eq, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hbound (pow_nonneg ht0.le _)).trans ?_
    have hpow : (1-t)^(n+1) * ((1-t)^n)⁻¹ = 1-t := by
      rw [pow_succ, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ ht0.ne'), one_mul]
    rw [← mul_assoc, hpow]
    exact mul_le_of_le_one_left (integral_nonneg hn) (by linarith [ht.1])

/-- Taylor averaging bounds the uniform norm by finitely many L¹ derivative norms on a
compact convex region. The estimate applies at every boundary point of the region. -/
theorem convex_taylor_average (hK : IsCompact K) (hconv : Convex ℝ K) {D : ℝ}
    (hD : 0 ≤ D) (hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D)
    {f : E n → F} (hf : ContDiff ℝ ∞ f) {x : E n} (hx : x ∈ K) :
    volume.real K * ‖f x‖ ≤
      (∑ k ∈ Finset.range (n+2), D^k * ∫ y in K, ‖iteratedFDeriv ℝ k f y‖) +
      D^(n+2) * ∫ y in K, ‖iteratedFDeriv ℝ (n+2) f y‖ := by
  let H (k : ℕ) (y : E n) := ‖iteratedFDeriv ℝ k f y‖
  let R (y : E n) := ∫ t in Icc (0 : ℝ) 1, (1-t)^(n+1) * H (n+2) (segmentPoint x y t)
  have hH (k : ℕ) : Continuous (H k) :=
    (hf.continuous_iteratedFDeriv (by simp)).norm
  have hR : IntegrableOn R K volume := by
    let G (z : E n × ℝ) := (1-z.2)^(n+1) * H (n+2) (segmentPoint x z.1 z.2)
    have hc : Continuous G := by
      have hs : Continuous (fun z : E n × ℝ => segmentPoint x z.1 z.2) := by
        unfold segmentPoint
        fun_prop
      exact (by fun_prop : Continuous (fun z : E n × ℝ => (1-z.2)^(n+1))).mul
        ((hH (n+2)).comp hs)
    have hi : Integrable G ((volume.restrict K).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict]
      exact hc.continuousOn.integrableOn_compact (hK.prod isCompact_Icc)
    exact hi.integral_prod_left
  have hterms (k : ℕ) : IntegrableOn (fun y => D^k * H k y) K volume :=
    ((hH k).const_mul _).continuousOn.integrableOn_compact hK
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  rw [← smul_eq_mul, ← setIntegral_const]
  have hmono := setIntegral_mono_on (μ := volume) (s := K) (f := fun _ => ‖f x‖)
    (g := fun y => (∑ k ∈ Finset.range (n+2), D^k * H k y) + D^(n+2) * R y)
    (integrable_const _) ((integrable_finsetSum _ fun k _ => hterms k).add (hR.const_mul _))
    hK.measurableSet (fun y hy => taylor_norm_segment_le hf (n+1) hD (hdiam x hx y hy))
  refine hmono.trans ?_
  rw [integral_add (integrable_finsetSum _ fun k _ => hterms k) (hR.const_mul _),
    integral_finsetSum _ (fun k _ => hterms k), integral_const_mul]
  simp_rw [integral_const_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (weighted_segment_average_le hK hconv hx (hH (n+2)) (fun _ => norm_nonneg _))
    (pow_nonneg hD (n+2))) (∑ k ∈ Finset.range (n+2), D^k * ∫ y in K, H k y)

end YauGap.Harmonic
