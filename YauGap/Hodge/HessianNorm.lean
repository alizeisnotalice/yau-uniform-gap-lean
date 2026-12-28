module

public import YauGap.Hodge.WeakGradientCharge
public import YauGap.Hodge.GradientEnergy
public import YauGap.Hodge.OneFormJet

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace Topology
open Filter Function Set
open YauGap.Geometry

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

/-- The squared tensor norm is frame independent, by the exact trace of the
adjoint composition. -/
theorem tensorNormSquared_eq_basis (T : LocalAmbient n →L[ℝ] LocalAmbient n)
    (b : OrthonormalBasis (Fin (n+2)) ℝ (LocalAmbient n)) :
    tensorNormSquared T = ∑ i,∑ j,⟪b i,T (b j)⟫_ℝ^2 := by
  have h (B : OrthonormalBasis (Fin (n+2)) ℝ (LocalAmbient n)) :
      (∑ i,∑ j,⟪B i,T (B j)⟫_ℝ^2) =
        LinearMap.trace ℝ (LocalAmbient n) (T.toLinearMap.adjoint ∘ₗ T.toLinearMap) := by
    rw [Finset.sum_comm,LinearMap.trace_eq_sum_inner _ B]
    apply Finset.sum_congr rfl
    intro j _
    rw [B.sum_sq_inner_right]
    change ‖T (B j)‖^2 = ⟪B j,(T.toLinearMap.adjoint) (T (B j))⟫_ℝ
    rw [LinearMap.adjoint_inner_right]
    change ‖T (B j)‖^2 = ⟪T (B j),T (B j)⟫_ℝ
    rw [real_inner_self_eq_norm_sq]
  exact (h (EuclideanSpace.basisFun (Fin (n+2)) ℝ)).trans (h b).symm

/-- For an actual radially constant scalar representative, the covariant
Hodge tensor norm equals the sphere Hessian energy used by the normal-chain
Reilly certificate. -/
theorem covariantGradientEnergy_eq_sphereHessianSquared {f : LocalAmbient n → ℝ}
    {q : LocalAmbient n} (hq : ‖q‖=1) (hf : ContDiffAt ℝ 2 f q)
    (hE : ∀ᶠ y in 𝓝 q, fderiv ℝ f y y=0) :
    covariantEnergy (gradient f) q=sphereHessianSquared f q := by
  let T := sphereTangentPlane q
  have hT : Module.finrank ℝ T=n+1 := by
    have : Fact (Module.finrank ℝ (LocalAmbient n)=(n+1)+1) := ⟨finrank_euclideanSpace_fin⟩
    apply Submodule.finrank_orthogonal_span_singleton
    intro h
    simp [h] at hq
  let b := (stdOrthonormalBasis ℝ T).reindex (finCongr hT)
  let e (i : Fin (n+1)) : LocalAmbient n := b i
  let eFull : Fin (n+2) → LocalAmbient n := Fin.cons q e
  have he : Orthonormal ℝ eFull := by
    change Orthonormal ℝ (Matrix.vecCons q e)
    refine orthonormal_vecCons_iff.mpr ⟨hq,?_,b.orthonormal⟩
    intro i
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property
  have hSpan := he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  let B := OrthonormalBasis.mk he hSpan.ge
  have hB : (B : Fin (n+2) → LocalAmbient n)=eFull := OrthonormalBasis.coe_mk he hSpan.ge
  let D := covariantDerivative (gradient f) q
  have hD₁ (w : LocalAmbient n) : ⟪q,D w⟫_ℝ=0 := by
    change ⟪q,sphereTangentProjection q (fderiv ℝ (radialTangentField (gradient f)) q w)⟫_ℝ=_
    exact (real_inner_comm _ _).trans (inner_sphereTangentProjection_position hq _)
  have hD₂ : D q=0 := covariantDerivative_position _ _
  have htan (i : Fin (n+1)) : ⟪q,e i⟫_ℝ=0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b i).property
  rw [covariantEnergy,tensorNormSquared_eq_basis _ B,hB,sphereHessianSquared_eq_frame hf he hE]
  change (∑ i,∑ j,⟪eFull i,D (eFull j)⟫_ℝ^2)=frameHessianSquared e f q
  rw [Fin.sum_univ_succ]
  simp only [eFull,Fin.cons_zero,hD₁,zero_pow (by decide : (2:ℕ)≠0),Finset.sum_const_zero,zero_add,
    Fin.cons_succ]
  unfold frameHessianSquared
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,hD₂,inner_zero_right,zero_pow (by decide : (2:ℕ)≠0),zero_add]
  apply Finset.sum_congr rfl
  intro j _
  rw [covariantGradient_eq_roundHessian hf hq (htan i) (htan j)]
  unfold roundHessian
  rw [hE.self_of_nhds,zero_mul,sub_zero,directionalDerivative_eq_second hf]
  rw [hf.isSymmSndFDerivAt (by simp) (e j) (e i)]


theorem covariantTensorPair_eq_inner (V B : LocalAmbient n → LocalAmbient n) (q : LocalAmbient n) :
    covariantTensorPair V B q =
      ⟪covariantCoordinates (covariantDerivative V q),covariantCoordinates (covariantDerivative B q)⟫_ℝ := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  unfold covariantTensorPair covariantCoordinates
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [Real.inner_apply,mul_comm]

end

end YauGap.Hodge
