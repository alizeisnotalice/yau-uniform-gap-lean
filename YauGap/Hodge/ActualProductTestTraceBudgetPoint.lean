module
public import YauGap.Hodge.ActualProductTestLipTracePhysical

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ} {ι:Type*}[Fintype ι]
local notation "V" => LocalAmbient n

/-- The genuine differentiated profile on one wall point. The support
is determined by the original f band even when the profile is
evaluated at j. The zero-cutoff derivative vanishes exactly. -/
theorem actualProduct_profile_trace_square (a χ p q:ι→ℝ)(Dχ:ι→V)(Df Y:V)
    {v C L:ℝ}(N:ℕ)(hC:0≤C)(hL:0≤L)
    (hχ:∀i,0≤χ i∧χ i≤1)(hZero:∀i,χ i=0→Dχ i=0)
    (ha:∀i,χ i≠0→|a i|≤C)
    (hN:((univ:Finset ι).filter (fun i=>χ i≠0)).card≤N)
    (hBand:∀i,χ i≠0→v∈Icc (1/4:ℝ) 4)
    (hp:∀i,|p i|≤L)(hq:∀i,|q i|≤L)
    (hY:Y=∑i,a i•(p i•Dχ i+(χ i*q i)•Df)):
    ‖Y‖^2≤2*(C*L)^2*((N:ℝ)*(∑i,‖Dχ i‖^2)+(N:ℝ)^2*(if v∈Icc (1/4:ℝ) 4 then ‖Df‖^2 else 0)):=by
  classical
  by_cases hv:v∈Icc (1/4:ℝ) 4
  · rw[if_pos hv]
    have h1:‖Y‖≤C*L*((∑i,‖Dχ i‖)+(∑i,χ i)*‖Df‖):=by
      rw[hY]
      refine (norm_sum_le _ _).trans ?_
      rw[mul_add,Finset.mul_sum,show C*L*((∑i,χ i)*‖Df‖)=(∑i,χ i)*(C*L*‖Df‖) by ring,Finset.sum_mul,←sum_add_distrib]
      apply sum_le_sum
      intro i _
      by_cases h0:χ i=0
      · rw[h0,hZero i h0]
        simp
      · rw[norm_smul,Real.norm_eq_abs]
        have hB:‖p i•Dχ i+(χ i*q i)•Df‖≤L*‖Dχ i‖+χ i*L*‖Df‖:=by
          refine (norm_add_le _ _).trans ?_
          rw[norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hχ i).1]
          exact add_le_add (mul_le_mul_of_nonneg_right (hp i) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hq i) (hχ i).1) (norm_nonneg _))
        exact (mul_le_mul (ha i h0) hB (norm_nonneg _) hC).trans_eq (by ring)
    have hSum:∑i,χ i≤(N:ℝ):=actualProduct_overlap_sum χ N (fun i=>(hχ i).2) hN
    have h2:=h1.trans (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hSum (norm_nonneg _)) _) (mul_nonneg hC hL))
    have hs:=pow_le_pow_left₀ (norm_nonneg _) h2 2
    have hCauchy:=actualProduct_overlap_gradient χ Dχ N hZero hN
    have hE':((∑i,‖Dχ i‖)+(N:ℝ)*‖Df‖)^2≤2*((N:ℝ)*(∑i,‖Dχ i‖^2)+(N:ℝ)^2*‖Df‖^2):=by
      nlinarith only[hCauchy,sq_nonneg ((∑i,‖Dχ i‖)-(N:ℝ)*‖Df‖)]
    rw[mul_pow] at hs
    exact hs.trans ((mul_le_mul_of_nonneg_left hE' (sq_nonneg (C*L))).trans_eq (by ring))
  · have hz:∀i,χ i=0:=fun i=>by by_contra h;exact hv (hBand i h)
    have hD:∀i,Dχ i=0:=fun i=>hZero i (hz i)
    rw[hY,if_neg hv]
    simp[hz,hD]

/-- The complementary differentiated coefficient term is bounded by
the actual sum of its squared trace gradients on the overlapping
physical supports. -/
theorem actualProduct_profile_other_square (χ p:ι→ℝ)(d:ι→V)
    {L:ℝ}(N:ℕ)(hL:0≤L)(hχ:∀i,0≤χ i∧χ i≤1)
    (hN:((univ:Finset ι).filter (fun i=>χ i≠0)).card≤N)
    (hp:∀i,|p i|≤L):
    ‖∑i,(χ i*p i)•d i‖^2≤L^2*(N:ℝ)*(∑i,‖d i‖^2):=by
  let g(i:ι):ℝ:=χ i*‖d i‖
  have hG(i:ι):0≤g i:=mul_nonneg (hχ i).1 (norm_nonneg _)
  have hN':((univ:Finset ι).filter (fun i=>g i≠0)).card≤N:=by
    apply (Finset.card_le_card ?_).trans hN
    intro i hi
    simp only[mem_filter] at hi ⊢
    exact ⟨hi.1,fun hz=>hi.2 (by simp[g,hz])⟩
  have h1:‖∑i,(χ i*p i)•d i‖≤L*(∑i,g i):=by
    refine (norm_sum_le _ _).trans ?_
    rw[Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw[norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hχ i).1]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hp i) (hχ i).1) (norm_nonneg _)).trans_eq (by dsimp[g];ring)
  have h2:=pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw[mul_pow] at h2
  have hGsq:=actualProduct_overlap_square g hG N hN'
  have hgr:∑i,g i^2≤∑i,‖d i‖^2:=sum_le_sum fun i _=>pow_le_pow_left₀ (hG i)
    (mul_le_of_le_one_left (norm_nonneg _) (hχ i).2) 2
  exact h2.trans ((mul_le_mul_of_nonneg_left (hGsq.trans (mul_le_mul_of_nonneg_left hgr (Nat.cast_nonneg N))) (sq_nonneg L)).trans_eq (by ring))

end YauGap.Hodge
