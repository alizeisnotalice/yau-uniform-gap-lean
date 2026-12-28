module

public import YauGap.Spectral.NormalChainStressWeak
public import YauGap.Spectral.BesselTraceContraction

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace MeasureTheory Topology
open YauGap.Geometry

namespace YauGap.Spectral

variable {n : ℕ}

/-- The exact true gradient-stress radial contraction. The bound uses
both tangent rank and positivity; no radial density is postulated. -/
theorem normal_chain_stress_radial_lower (x y : LocalAmbient n)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (f : LocalAmbient n → ℝ)
    {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hs : tsupport b ⊆ Ioo 0 (Real.pi/2))
    (hB : ∀ t, 0 ≤ b t) :
    let r := normalChainAngularRadius x y
    normalChainStressContraction f (besselTraceSphereCutoff x b) y ≥
      ‖sphereProjectedGradient f y‖^2 *
        ((n:ℝ) * (Real.cos r * normalChainRadialCutoff b r) - Real.sin r*b r) := by
  let r := normalChainAngularRadius x y
  let u := normalChainRadialUnit x y
  let g := sphereProjectedGradient f y
  let Y := besselTraceSphereCutoff x b
  let A := normalChainRadialCutoff b r * Real.cos r
  let d := Real.sin r * b r
  have hD : 0 ≤ d := mul_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)) (hB _)
  have hUg : ⟪y,u⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (bessel_trace_radial_unit_tangent x y hy)
  have hG : ⟪y,g⟫_ℝ = 0 := inner_sphereProjectedGradient_position hy
  obtain ⟨e,he⟩ := exists_position_orthonormalFrame hy
  let ef : Fin (n+2) → LocalAmbient n := Fin.cons y e
  have hSpan := he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  let B := OrthonormalBasis.mk he hSpan.ge
  have hBe : (B : Fin (n+2) → LocalAmbient n) = ef := OrthonormalBasis.coe_mk _ _
  have hE (i : Fin (n+1)) : ⟪y,e i⟫_ℝ = 0 := by
    have hh := (orthonormal_iff_ite.mp he) (0 : Fin (n+2)) i.succ
    have hne : (0 : Fin (n+2)) ≠ i.succ := by
      intro h
      have hh := congrArg Fin.val h
      simp at hh
    simpa only [Fin.cons_zero,Fin.cons_succ,if_neg hne] using hh
  have hN (i : Fin (n+1)) : ‖e i‖ = 1 := by
    simpa only [Fin.cons_succ] using he.norm_eq_one i.succ
  have hU : (∑ i, ⟪u,e i⟫_ℝ^2) = ‖u‖^2 := by
    have h := B.sum_sq_inner_right u
    rw [hBe, Fin.sum_univ_succ] at h
    simp only [ef,Fin.cons_zero,Fin.cons_succ,hUg,zero_pow (by norm_num : 2≠0),zero_add] at h
    have hU' : ⟪u,y⟫_ℝ = 0 := (real_inner_comm _ _).trans hUg
    have h' : (∑ i, ⟪e i,u⟫_ℝ^2) = ‖u‖^2 := by
      simpa only [hU', zero_pow (by norm_num : 2≠0),zero_add] using h
    calc
      _ = ∑ i, ⟪e i,u⟫_ℝ^2 := Finset.sum_congr rfl fun i _ => by rw [real_inner_comm u (e i)]
      _ = _ := h' 
  have hTerm (i : Fin (n+1)) : ⟪fderiv ℝ Y y (e i),e i⟫_ℝ =
      A - d * ⟪u,e i⟫_ℝ^2 := by
    have h := bessel_trace_sphere_cutoff_fderiv_pair x y (e i) (e i) hx hy (hE i) (hE i) hb hs
    change ⟪fderiv ℝ Y y (e i),e i⟫_ℝ = A * ⟪e i,e i⟫_ℝ -
      d * ⟪u,e i⟫_ℝ * ⟪u,e i⟫_ℝ at h
    rw [real_inner_self_eq_norm_sq,hN,one_pow,mul_one] at h
    rw [h]
    ring
  have hDiv : sphereDivergence Y y = (n+1:ℝ)*A - d*‖u‖^2 := by
    rw [sphereDivergence_eq_frame Y he,sphereDivergenceInFrame]
    simp_rw [hTerm,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,hU]
  have hGTerm : ⟪g,fderiv ℝ Y y g⟫_ℝ = A*‖g‖^2 - d*⟪u,g⟫_ℝ^2 := by
    rw [real_inner_comm]
    have h := bessel_trace_sphere_cutoff_fderiv_pair x y g g hx hy hG hG hb hs
    change ⟪fderiv ℝ Y y g,g⟫_ℝ = A*⟪g,g⟫_ℝ -
      d * ⟪u,g⟫_ℝ * ⟪u,g⟫_ℝ at h
    rw [h,real_inner_self_eq_norm_sq]
    ring
  have hu : ‖u‖ ≤ 1 := bessel_trace_radial_unit_norm_le x y hx hy
  have hu₂ : ‖u‖^2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hmul : d * ‖u‖^2 ≤ d := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu₂ hD
  have hmul' := mul_le_mul_of_nonneg_left hmul (sq_nonneg ‖g‖)
  have hSq : 0 ≤ d*⟪u,g⟫_ℝ^2 := mul_nonneg hD (sq_nonneg _)
  change ‖g‖^2 * sphereDivergence Y y - ⟪g,fderiv ℝ Y y g⟫_ℝ ≥
    ‖g‖^2*((n:ℝ)* (Real.cos r * normalChainRadialCutoff b r)-d)
  rw [hDiv,hGTerm]
  change _ ≥ ‖g‖^2*((n:ℝ)*(Real.cos r * normalChainRadialCutoff b r)-d)
  rw [mul_comm (Real.cos r) (normalChainRadialCutoff b r)]
  change _ ≥ ‖g‖^2*((n:ℝ)*A-d)
  nlinarith only [hmul',hSq]

end YauGap.Spectral
