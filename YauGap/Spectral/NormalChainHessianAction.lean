module

public import YauGap.Spectral.NormalChainChainPair

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Hodge

namespace YauGap.Spectral

variable {n : ℕ}

/-- Actual mixed Hessian action bound, including distinct tangent
arguments. This uses the true matrix Hilbert--Schmidt norm. -/
theorem normal_chain_tensor_action_le (T : LocalAmbient n →L[ℝ] LocalAmbient n)
    (u v : LocalAmbient n) :
    |⟪v,T u⟫_ℝ| ≤ Real.sqrt (tensorNormSquared T)*‖u‖*‖v‖ := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let a (ij : Fin (n+2) × Fin (n+2)) := ⟪b ij.1,T (b ij.2)⟫_ℝ
  let d (ij : Fin (n+2) × Fin (n+2)) := ⟪b ij.1,v⟫_ℝ*⟪b ij.2,u⟫_ℝ
  have h : ⟪v,T u⟫_ℝ = ∑ ij,a ij*d ij := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    have hV : v = ∑ i, ⟪b i,v⟫_ℝ • b i := (b.sum_repr' v).symm
    have hU : u = ∑ j, ⟪b j,u⟫_ℝ • b j := (b.sum_repr' u).symm
    nth_rw 1 [hV]
    nth_rw 1 [hU]
    simp only [inner_sum, sum_inner, map_sum, map_smul,real_inner_smul_left,real_inner_smul_right,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change _ = ⟪b j,T (b i)⟫_ℝ*(⟪b j,v⟫_ℝ*⟪b i,u⟫_ℝ)
    ring
  have ha : ∑ ij, (a ij)^2 = tensorNormSquared T := by
    rw [tensorNormSquared_eq_basis T b,Fintype.sum_prod_type]
  have hd : ∑ ij, (d ij)^2 = ‖u‖^2*‖v‖^2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [d,mul_pow,← Finset.mul_sum,b.sum_sq_inner_right,← Finset.sum_mul]
    rw [b.sum_sq_inner_right,mul_comm]
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n+2)×Fin (n+2))) a d
  rw [← h,ha,hd] at hsq
  have hT := tensorNormSquared_nonneg T
  have hS := Real.sq_sqrt hT
  have hsq' : |⟪v,T u⟫_ℝ|^2 ≤ (Real.sqrt (tensorNormSquared T)*‖u‖*‖v‖)^2 := by
    rw [sq_abs,mul_pow,mul_pow,hS]
    nlinarith only [hsq]
  nlinarith only [hsq',abs_nonneg ⟪v,T u⟫_ℝ,
    show 0 ≤ Real.sqrt (tensorNormSquared T)*‖u‖*‖v‖ by positivity]

theorem normal_chain_roundHessian_action_le
    {f : LocalAmbient n → ℝ} {q u v : LocalAmbient n}
    (hq : ‖q‖=1) (hf : ContDiffAt ℝ 2 f q)
    (hE : ∀ᶠ y in 𝓝 q,fderiv ℝ f y y=0)
    (hu : ⟪q,u⟫_ℝ=0) (hv : ⟪q,v⟫_ℝ=0) :
    |roundHessian f q u v| ≤ Real.sqrt (sphereHessianSquared f q)*‖u‖*‖v‖ := by
  rw [← covariantGradient_eq_roundHessian hf hq hv hu,
    ← covariantGradientEnergy_eq_sphereHessianSquared hq hf hE]
  exact normal_chain_tensor_action_le _ u v

end YauGap.Spectral
