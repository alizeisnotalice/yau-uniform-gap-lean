module
public import YauGap.Hodge.ActualProductTestReplacementIntegral

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ} {ι:Type*}[Fintype ι]
local notation "V" => LocalAmbient n

theorem actualProduct_overlap_sum (χ:ι→ℝ)(N:ℕ)
    (hχ:∀i,χ i≤1)(hN:((univ:Finset ι).filter (fun i=>χ i≠0)).card≤N):
    (∑i,χ i)≤(N:ℝ):=by
  classical
  let J:Finset ι:=univ.filter (fun i=>χ i≠0)
  have h1:(∑i,χ i)=∑i∈J,χ i:=by
    symm;apply sum_subset (filter_subset _ _)
    intro i hi hn
    by_contra h
    exact hn (mem_filter.mpr ⟨hi,h⟩)
  rw[h1]
  calc
    _≤∑i∈J,(1:ℝ):=sum_le_sum fun i _=>hχ i
    _=J.card:=by simp
    _≤_:=by exact_mod_cast hN

theorem actualProduct_overlap_gradient (χ:ι→ℝ)(g:ι→V)(N:ℕ)
    (hZero:∀i,χ i=0→g i=0)
    (hN:((univ:Finset ι).filter (fun i=>χ i≠0)).card≤N):
    (∑i,‖g i‖)^2≤(N:ℝ)*(∑i,‖g i‖^2):=by
  apply actualProduct_overlap_square (fun i=>‖g i‖) (fun i=>norm_nonneg _) N
  apply (Finset.card_le_card ?_).trans hN
  intro i hi
  simp only[mem_filter,mem_univ,true_and] at hi ⊢
  refine ⟨hi.1,?_⟩
  intro h
  exact hi.2 (by rw[hZero i h,norm_zero])

/-- Pairing replacement at one point; the two gradients are never
replaced independently of the same cutoff coefficients. -/
theorem actualProduct_profile_pair_local
    (a χ pF pJ qF qJ:ι→ℝ)(Dχ:ι→V)(Df Dj Yf Yj:V)
    {v u C L:ℝ}(N:ℕ)(hC:0≤C)(hL:0≤L)
    (hχ:∀i,0≤χ i∧χ i≤1)(hZero:∀i,χ i=0→Dχ i=0)
    (ha:∀i,χ i≠0→|a i|≤C)
    (hN:((univ:Finset ι).filter (fun i=>χ i≠0)).card≤N)
    (hBand:∀i,χ i≠0→v∈Icc (1/4:ℝ) 4)
    (hp:∀i,|pF i-pJ i|≤L*min 1 |v-u|)
    (hq:∀i,|qF i-qJ i|≤L*min 1 |v-u|)
    (hQ:∀i,|qJ i|≤L)
    (hF:Yf=∑i,a i•(pF i•Dχ i+(χ i*qF i)•Df))
    (hJ:Yj=∑i,a i•(pJ i•Dχ i+(χ i*qJ i)•Dj)):
    let F:=if v∈Icc (1/4:ℝ) 4 then ‖Df‖ else 0
    let A:=F*min 1 |v-u|
    |⟪Df,Yf⟫_ℝ-⟪Dj,Yj⟫_ℝ|≤
      C*L*(A*(∑i,‖Dχ i‖)+(N:ℝ)*(A*F)+(N:ℝ)*(F*‖Df-Dj‖))+‖Df-Dj‖*‖Yj‖:=by
  classical
  dsimp only
  by_cases hv:v∈Icc (1/4:ℝ) 4
  · rw[if_pos hv]
    have hW:0≤min 1 |v-u|:=le_min zero_le_one (abs_nonneg _)
    have hD:=actualProduct_profile_local_diff a χ pF pJ qF qJ Dχ Df Dj hW hC hL
      (fun i=>(hχ i).1) hZero ha hp hq hQ
    rw[←hF,←hJ] at hD
    have hS:0≤∑i,χ i:=sum_nonneg fun i _=>(hχ i).1
    have hN':(∑i,χ i)≤(N:ℝ):=actualProduct_overlap_sum χ N (fun i=>(hχ i).2) hN
    have hPos:0≤min 1 |v-u| * ‖Df‖+‖Df-Dj‖:=by positivity
    have he:⟪Df,Yf⟫_ℝ-⟪Dj,Yj⟫_ℝ=⟪Df,Yf-Yj⟫_ℝ+⟪Df-Dj,Yj⟫_ℝ:=by
      rw[inner_sub_right,inner_sub_left];ring
    rw[he]
    calc
      _≤|⟪Df,Yf-Yj⟫_ℝ|+|⟪Df-Dj,Yj⟫_ℝ|:=abs_add_le _ _
      _≤‖Df‖*‖Yf-Yj‖+‖Df-Dj‖*‖Yj‖:=add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _≤‖Df‖*(C*L*(min 1 |v-u| *(∑i,‖Dχ i‖)+(N:ℝ)*(min 1 |v-u| *‖Df‖+‖Df-Dj‖)))+‖Df-Dj‖*‖Yj‖:=by
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact hD.trans (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hN' hPos) _) (mul_nonneg hC hL))
      _=_:=by ring
  · rw[if_neg hv]
    have hz:∀i,χ i=0:=fun i=>by by_contra h;exact hv (hBand i h)
    have hD0:∀i,Dχ i=0:=fun i=>hZero i (hz i)
    rw[hF,hJ]
    simp only[hz,hD0,smul_zero,zero_mul,zero_smul,zero_add,sum_const_zero,inner_zero_right,sub_self,abs_zero]
    positivity

/-- Zeroth-order profile substitution on the same physical band. -/
theorem actualProduct_profile_value_pair_local
    (a χ pF pJ:ι→ℝ){v u C L:ℝ}(hC:0≤C)(hL:0≤L)
    (hχ:∀i,0≤χ i)(ha:∀i,χ i≠0→|a i|≤C)
    (hBand:∀i,χ i≠0→v∈Icc (1/4:ℝ) 4)
    (hp:∀i,|pF i-pJ i|≤L*|v-u|):
    |v*(∑i,a i*(χ i*pF i))-v*(∑i,a i*(χ i*pJ i))|≤
       (4*C*L)*(|v-u| *(∑i,χ i)):=by
  by_cases hv:v∈Icc (1/4:ℝ) 4
  · rw[←mul_sub,abs_mul]
    have hv':|v|≤4:=by rw[abs_of_nonneg (by linarith only[hv.1])];exact hv.2
    exact (mul_le_mul hv' (actualProduct_profile_value_local_diff a χ pF pJ hC hL hχ ha hp)
      (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  · have hz:∀i,χ i=0:=fun i=>by by_contra h;exact hv (hBand i h)
    simp[hz]

end YauGap.Hodge
