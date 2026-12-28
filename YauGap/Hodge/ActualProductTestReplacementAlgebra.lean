module
public import YauGap.Hodge.ActualProductTestReplacementBand

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ} {ι:Type*}[Fintype ι]
local notation "V" => LocalAmbient n

/-- Literal local product derivative after replacing j by f. The
same coefficients a are used on both sides and need a bound only
where the actual cutoff is nonzero. -/
theorem actualProduct_profile_local_diff
    (a χ pF pJ qF qJ:ι→ℝ)(Dχ:ι→V)(Df Dj:V)
    {om C L:ℝ}(hom:0≤om)(hC:0≤C)(hL:0≤L)
    (hχ:∀i,0≤χ i)(hZero:∀i,χ i=0→Dχ i=0)
    (ha:∀i,χ i≠0→|a i|≤C)
    (hp:∀i,|pF i-pJ i|≤L*om)(hq:∀i,|qF i-qJ i|≤L*om)(hV:∀i,|qJ i|≤L):
    ‖(∑i,a i•(pF i•Dχ i+(χ i*qF i)•Df))-
      (∑i,a i•(pJ i•Dχ i+(χ i*qJ i)•Dj))‖≤
      C*L*(om*(∑i,‖Dχ i‖)+(∑i,χ i)*(om*‖Df‖+‖Df-Dj‖)):=by
  classical
  rw[←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw[mul_add,←mul_assoc (C*L) om,Finset.mul_sum,show C*L*((∑i,χ i)*(om*‖Df‖+‖Df-Dj‖))=
      (∑i,χ i)*(C*L*(om*‖Df‖+‖Df-Dj‖)) by ring,Finset.sum_mul,←sum_add_distrib]
  refine sum_le_sum fun i _=>?_ 
  by_cases h0:χ i=0
  · rw[h0,hZero i h0]
    simp
  · have he:a i•(pF i•Dχ i+(χ i*qF i)•Df)-a i•(pJ i•Dχ i+(χ i*qJ i)•Dj)=
      a i•((pF i-pJ i)•Dχ i+χ i•((qF i-qJ i)•Df+qJ i•(Df-Dj))):=by
      module
    rw[he,norm_smul,Real.norm_eq_abs]
    have hF:‖(pF i-pJ i)•Dχ i‖≤L*om*‖Dχ i‖:=by
      rw[norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hp i) (norm_nonneg _)
    have hD:‖(qF i-qJ i)•Df+qJ i•(Df-Dj)‖≤L*(om*‖Df‖+‖Df-Dj‖):=by
      refine (norm_add_le _ _).trans ?_
      rw[norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
      exact (add_le_add (mul_le_mul_of_nonneg_right (hq i) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hV i) (norm_nonneg _))).trans_eq (by ring)
    have hT:‖χ i•((qF i-qJ i)•Df+qJ i•(Df-Dj))‖≤χ i*(L*(om*‖Df‖+‖Df-Dj‖)):=by
      rw[norm_smul,Real.norm_eq_abs,abs_of_nonneg (hχ i)]
      exact mul_le_mul_of_nonneg_left hD (hχ i)
    exact (mul_le_mul (ha i h0) ((norm_add_le _ _).trans (add_le_add hF hT)) (norm_nonneg _) hC).trans_eq (by ring)

theorem actualProduct_profile_value_local_diff
    (a χ pF pJ:ι→ℝ){v u C L:ℝ}(hC:0≤C)(hL:0≤L)
    (hχ:∀i,0≤χ i)(ha:∀i,χ i≠0→|a i|≤C)
    (hp:∀i,|pF i-pJ i|≤L*|v-u|):
    |(∑i,a i*(χ i*pF i))-(∑i,a i*(χ i*pJ i))|≤C*L*|v-u| *(∑i,χ i):=by
  rw[←sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _=>?_ )
  by_cases h0:χ i=0
  · simp[h0]
  · rw[show a i*(χ i*pF i)-a i*(χ i*pJ i)=a i*χ i*(pF i-pJ i) by ring,abs_mul,abs_mul,abs_of_nonneg (hχ i)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (ha i h0) (hχ i)) (hp i) (abs_nonneg _) (mul_nonneg hC (hχ i))).trans_eq (by ring)

/-- Fourfold spatial overlap (or the finite profile multiple thereof)
controls a sum of norms in L² by the actual individual squared
gradient budgets. -/
theorem actualProduct_overlap_square (g:ι→ℝ) (hg:∀i,0≤g i)(N:ℕ)
    (hN:((univ:Finset ι).filter (fun i=>g i≠0)).card≤N):
    (∑i,g i)^2≤(N:ℝ)*(∑i,g i^2):=by
  classical
  let J:Finset ι:=univ.filter (fun i=>g i≠0)
  have h1:(∑i,g i)=∑i∈J,g i:=by
    symm;apply sum_subset (filter_subset _ _)
    intro i hi hnot
    by_contra h
    exact hnot (mem_filter.mpr ⟨hi,h⟩)
  have h2:(∑i,g i^2)=∑i∈J,g i^2:=by
    symm;apply sum_subset (filter_subset _ _)
    intro i hi hnot
    have hh:g i=0:=by by_contra h;exact hnot (mem_filter.mpr ⟨hi,h⟩)
    simp[hh]
  rw[h1,h2]
  have h:=Finset.sum_mul_sq_le_sq_mul_sq J (fun _=>(1:ℝ)) g
  simp only[one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (sum_nonneg fun _ _=>sq_nonneg _))

end YauGap.Hodge
