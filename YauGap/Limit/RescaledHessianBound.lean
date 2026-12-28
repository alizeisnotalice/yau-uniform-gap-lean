module

public import YauGap.Geometry.ReillyHarmonicField
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public noncomputable section

open scoped BigOperators ContDiff InnerProductSpace Topology
open Filter Function InnerProductSpace Set

namespace YauGap.Limit

open Geometry

private theorem bilinear_apply_sq_le_frameSq
    {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (e : ι → F) (a : ι → ℝ) {w : F}
    (hw : ∑ i, a i • e i = w) :
    (B w w) ^ 2 ≤ (∑ i, ∑ j, (B (e i) (e j)) ^ 2) * (∑ i, a i ^ 2) ^ 2 := by
  classical
  have hEval : B w w = ∑ ij : ι × ι, B (e ij.1) (e ij.2) * (a ij.1 * a ij.2) := by
    have h₁ (w' : F) : B w w' = ∑ i, a i * B (e i) w' := by
      change (ContinuousLinearMap.apply ℝ ℝ w' ∘L B) w = _
      rw [← hw, map_sum]
      simp only [map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    have h₂ (w' : F) : B w' w = ∑ i, a i * B w' (e i) := by
      rw [← hw, map_sum]
      simp only [map_smul, smul_eq_mul]
    rw [h₁, Fintype.sum_prod_type]
    simp only [h₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hEval]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans_eq ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [mul_pow, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← pow_two]

/-- The square of the intrinsic Hessian applied to one direction is controlled
by the genuine squared spherical Hessian used in the Reilly identity. -/
theorem roundHessian_directional_sq_le_sphereHessianSquared
    {n : ℕ} {f : LocalAmbient n → ℝ} {q w : LocalAmbient n}
    (hq : ‖q‖ = 1) (hw : ⟪q, w⟫_ℝ = 0) (hf : ContDiffAt ℝ 2 f q)
    (hE : ∀ᶠ y in 𝓝 q, fderiv ℝ f y y = 0) :
    (roundHessian f q w w) ^ 2 ≤ sphereHessianSquared f q * ‖w‖ ^ 4 := by
  obtain ⟨e, he⟩ := exists_position_orthonormalFrame hq
  have hSpan := he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  let b := OrthonormalBasis.mk he hSpan.ge
  have hb : (b : Fin (n + 2) → LocalAmbient n) = Fin.cons q e := OrthonormalBasis.coe_mk _ _
  have hsum := b.sum_repr' w
  rw [hb, Fin.sum_univ_succ, Fin.cons_zero, hw, zero_smul, zero_add] at hsum
  simp only [Fin.cons_succ] at hsum
  have hsq := b.sum_sq_inner_right w
  rw [hb, Fin.sum_univ_succ, Fin.cons_zero, hw, zero_pow (by decide : 2 ≠ 0), zero_add] at hsq
  simp only [Fin.cons_succ] at hsq
  rw [sphereHessianSquared_eq_frame hf he hE, roundHessian, hE.self_of_nhds, zero_mul, sub_zero]
  have heval := bilinear_apply_sq_le_frameSq (fderiv ℝ (fderiv ℝ f) q) e
    (fun i => ⟪e i, w⟫_ℝ) hsum
  rw [hsq, ← pow_mul] at heval
  simpa only [frameHessianSquared, directionalDerivative_eq_second hf] using heval

end YauGap.Limit
