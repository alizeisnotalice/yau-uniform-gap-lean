module

public import YauGap.Contacts
public import YauGap.Geometry.ReillyFlux
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Actual Householder chord reflection and contact-angle algebra -/

@[expose] public noncomputable section

open Set Function Filter
open scoped InnerProductSpace BigOperators Topology

namespace YauGap.Contacts

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Reflection in the hyperplane perpendicular to the given vector. -/
def contactReflect (w : V) : V ≃ₗᵢ[ℝ] V := (ℝ ∙ w)ᗮ.reflection

theorem contactReflect_apply (w z : V) :
    contactReflect w z = z - (2*⟪w,z⟫_ℝ / ‖w‖^2) • w := by
  rw [contactReflect,Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  simp only [two_smul, ← add_smul, ← two_mul, ← mul_div_assoc]
  change -((2*⟪w,z⟫_ℝ / ‖w‖^2) • w-z) = z-(2*⟪w,z⟫_ℝ / ‖w‖^2) • w
  abel

theorem contactReflect_involutive (w : V) : Function.Involutive (contactReflect w) :=
  Submodule.reflection_involutive _

theorem contactReflect_swap {x y : V} (h : ‖x‖ = ‖y‖) :
    contactReflect (x-y) x = y := Submodule.reflection_sub h

theorem contactReflect_neg_axis (w : V) : contactReflect w w = -w :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg w

theorem contactReflect_fixed {w z : V} (h : ⟪w,z⟫_ℝ = 0) :
    contactReflect w z = z := by
  rw [contactReflect_apply,h,mul_zero,zero_div,zero_smul,sub_zero]

theorem contactReflect_selfAdjoint (w a b : V) :
    ⟪contactReflect w a,b⟫_ℝ = ⟪a,contactReflect w b⟫_ℝ := by
  have H := (contactReflect w).inner_map_map a (contactReflect w b)
  rwa [contactReflect_involutive w b] at H

theorem contactReflect_inner (w x y : V) :
    ⟪x,contactReflect w y⟫_ℝ =
      ⟪x,y⟫_ℝ - 2*⟪x,w⟫_ℝ*⟪w,y⟫_ℝ/‖w‖^2 := by
  rw [contactReflect_apply,inner_sub_right,real_inner_smul_right]
  ring

theorem sum_projection_inner_sq {m : ℕ} (P : Submodule ℝ V)
    (E : OrthonormalBasis (Fin m) ℝ P) (z : V) :
    ∑ j, ⟪(E j : V),z⟫_ℝ^2 = ‖P.starProjection z‖^2 := by
  have H := E.sum_sq_inner_right (P.orthogonalProjectionOnto z)
  rw [← P.norm_coe] at H
  change ∑ j, ⟪E j,P.orthogonalProjectionOnto z⟫_ℝ^2 = ‖P.starProjection z‖^2 at H
  rw [← H]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  change ⟪(E i : V), z⟫_ℝ = ⟪(E i : V),P.starProjection z⟫_ℝ
  rw [← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (E i).property]

theorem reflected_basis_trace {m : ℕ} (P : Submodule ℝ V)
    (E : OrthonormalBasis (Fin m) ℝ P) (w : V) :
    ∑ j, ⟪(E j : V),contactReflect w (E j)⟫_ℝ =
      (m:ℝ) - 2*‖P.starProjection w‖^2/‖w‖^2 := by
  calc
    _ = ∑ j, ((1:ℝ) - (2/‖w‖^2)*⟪(E j : V),w⟫_ℝ^2) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [contactReflect_inner,real_inner_comm w (E j : V),real_inner_self_eq_norm_sq]
      have h : ‖(E j : V)‖ = 1 := E.orthonormal.norm_eq_one j
      rw [h]
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,sum_projection_inner_sq]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
      ring

theorem norm_sq_orthogonal_sub {u h : V} (hh : ‖h‖ = 1) :
    ‖u-⟪h,u⟫_ℝ • h‖^2 = ‖u‖^2-⟪h,u⟫_ℝ^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right]
  simp only [real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,hh, mul_one, sq_abs]
  rw [real_inner_comm u h]
  ring

theorem normal_angle_sum_le {h u v : V}
    (hh : ‖h‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ⟪u,h⟫_ℝ^2 + ⟪v,h⟫_ℝ^2 ≤ 1 + |⟪u,v⟫_ℝ| := by
  let x := ⟪u,h⟫_ℝ
  let y := ⟪v,h⟫_ℝ
  let w := x • u+y • v
  let S := x^2+y^2
  have hs : 0 ≤ S := by dsimp [S]; positivity
  have hw : ⟪h,w⟫_ℝ = S := by
    dsimp only [w,S,x,y]
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_comm h u,real_inner_comm h v]
    ring
  have hw2 : ‖w‖^2 = S+2*x*y*⟪u,v⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [w]
    rw [inner_add_left,inner_add_right,inner_add_right]
    simp only [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,hu,hv,one_pow,mul_one,sq_abs]
    rw [real_inner_comm v u]
    dsimp only [S]
    ring
  have hC := abs_real_inner_le_norm h w
  rw [hh,one_mul,hw,abs_of_nonneg hs] at hC
  have hS2 : S^2 ≤ ‖w‖^2 := by nlinarith only [hC,hs,norm_nonneg w]
  have hab : 2*x*y*⟪u,v⟫_ℝ ≤ S*|⟪u,v⟫_ℝ| := by
    calc
      _ ≤ |2*x*y*⟪u,v⟫_ℝ| := le_abs_self _
      _ = 2 * |x| * |y| * |⟪u,v⟫_ℝ| := by simp only [abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        dsimp [S]
        nlinarith only [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  rw [hw2] at hS2
  have hineq : S^2 ≤ (1+|⟪u,v⟫_ℝ|)*S := by nlinarith only [hS2,hab]
  change S ≤ _
  by_cases hpos : S = 0
  · rw [hpos]
    positivity
  · exact (mul_le_mul_iff_right₀ (lt_of_le_of_ne hs (Ne.symm hpos))).mp
      (by simpa only [pow_two, mul_comm] using hineq)

theorem normal_angle_lower {h u v : V}
    (hh : ‖h‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha2 : a^2 = 1-⟪u,h⟫_ℝ^2) (hb2 : b^2 = 1-⟪v,h⟫_ℝ^2) :
    |⟪u,h⟫_ℝ| - b^2 - a*b ≤ |⟪u,v⟫_ℝ| := by
  let x := ⟪u,h⟫_ℝ
  let y := ⟪v,h⟫_ℝ
  let U := u-x • h
  let W := v-y • h
  have hx : |x| ≤ 1 := by dsimp [x]; simpa [hu,hh] using abs_real_inner_le_norm u h
  have hy : |y| ≤ 1 := by dsimp [y]; simpa [hv,hh] using abs_real_inner_le_norm v h
  have hU : ‖U‖ = a := by
    have H := norm_sq_orthogonal_sub (u:=u) hh
    rw [hu,one_pow,real_inner_comm u h,←ha2] at H
    exact (sq_eq_sq₀ (norm_nonneg _) ha).mp H
  have hW : ‖W‖ = b := by
    have H := norm_sq_orthogonal_sub (u:=v) hh
    rw [hv,one_pow,real_inner_comm v h,←hb2] at H
    exact (sq_eq_sq₀ (norm_nonneg _) hb).mp H
  have hInner : ⟪U,W⟫_ℝ = ⟪u,v⟫_ℝ-x*y := by
    dsimp only [U,W]
    rw [inner_sub_left,inner_sub_right,inner_sub_right]
    simp only [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,hh,one_pow]
    rw [real_inner_comm v h]
    dsimp only [x,y]
    ring
  have hC := abs_real_inner_le_norm U W
  rw [hInner,hU,hW] at hC
  have hR : |x*y| ≤ |⟪u,v⟫_ℝ| + a*b := by
    calc
      _ = |⟪u,v⟫_ℝ - (⟪u,v⟫_ℝ-x*y)| := by ring_nf
      _ ≤ |⟪u,v⟫_ℝ|+|⟪u,v⟫_ℝ-x*y| := abs_sub _ _
      _ ≤ _ := add_le_add_right hC _
  rw [abs_mul] at hR
  have hy2 : 1-b^2 ≤ |y| := by
    change b^2 = 1-y^2 at hb2
    nlinarith only [hb2,sq_abs y,mul_nonneg (abs_nonneg y) (sub_nonneg.mpr hy)]
  have hxy := mul_le_mul_of_nonneg_left hy2 (abs_nonneg x)
  have hxB := mul_le_mul_of_nonneg_right hx (sq_nonneg b)
  change |x|-b^2-a*b ≤ _
  nlinarith only [hR,hxy,hxB]

end YauGap.Contacts
