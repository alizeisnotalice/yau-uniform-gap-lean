module

public import YauGap.Rotation.ContactDistributionReceiver
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! A smooth varying positive metric is written using a fixed finite
family of rank-one directions with nonnegative coefficients. All ordered
pairs (including the diagonal) are deliberately retained; the off diagonal
matrix has zero diagonal, so no erased-index cardinalities are needed. -/
@[expose] public noncomputable section
open Set Matrix
open scoped BigOperators
namespace YauGap.Rotation

variable {n:ℕ}
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev PositiveDirectionIndex (n:ℕ) := Fin n ⊕ ((Fin n × Fin n) × Bool)

def offDiagonal (A:Matrix (Fin n) (Fin n) ℝ) (i j:Fin n) : ℝ :=
  if i=j then 0 else A i j

def positiveDirection (v:Fin n→E) : PositiveDirectionIndex n→E
  | .inl i=>v i
  | .inr ((i,j),true)=>v i+v j
  | .inr ((i,j),false)=>v i-v j

def positiveWeight (δ:ℝ) (A:Matrix (Fin n) (Fin n) ℝ) : PositiveDirectionIndex n→ℝ
  | .inl i=>A i i-(n:ℝ)*δ
  | .inr ((i,j),true)=>(δ+offDiagonal A i j)/4
  | .inr ((i,j),false)=>(δ-offDiagonal A i j)/4

theorem positiveWeight_nonneg {δ:ℝ} {A:Matrix (Fin n) (Fin n) ℝ}
    (hδ:0≤δ) (hDiag:∀ i,(n:ℝ)*δ≤A i i)
    (hOff:∀ i j,i≠j→|A i j|≤δ) (k:PositiveDirectionIndex n) :
    0≤positiveWeight δ A k := by
  cases k with
  | inl i=>exact sub_nonneg.mpr (hDiag i)
  | inr ijb=>
    rcases ijb with ⟨⟨i,j⟩,b⟩
    have H:|offDiagonal A i j|≤δ:=by
      by_cases h:i=j
      · simp [offDiagonal,h,hδ]
      · exact (by simpa [offDiagonal,h] using hOff i j h)
    cases b
    · change 0≤(δ-offDiagonal A i j)/4
      exact div_nonneg (sub_nonneg.mpr ((le_abs_self _).trans H)) (by norm_num)
    · change 0≤(δ+offDiagonal A i j)/4
      exact div_nonneg (by linarith [neg_le_abs (offDiagonal A i j)]) (by norm_num)

theorem direction_pair_expand (B:E→L[ℝ] E→L[ℝ] ℝ) (u v:E) (δ a:ℝ) :
    ((δ+a)/4)*B (u+v) (u+v)+((δ-a)/4)*B (u-v) (u-v)=
      (δ/2)*(B u u+B v v)+(a/2)*(B u v+B v u) := by
  simp [map_add,map_sub]
  ring

theorem positiveDirection_trace (A:Matrix (Fin n) (Fin n) ℝ)
    (hA:∀ i j,A i j=A j i) (δ:ℝ) (v:Fin n→E) (B:E→L[ℝ] E→L[ℝ] ℝ) :
    (∑ k,positiveWeight δ A k*B (positiveDirection v k) (positiveDirection v k))=
      ∑ i,∑ j,A i j*B (v i) (v j) := by
  classical
  let H (i j:Fin n):ℝ:=B (v i) (v j)
  let off:=offDiagonal A
  have hOff:∀ i j,off i j=off j i:=by
    intro i j
    unfold off offDiagonal
    by_cases h:i=j
    · subst j;simp
    · rw [if_neg h,if_neg (Ne.symm h),hA]
  have hPair (i j:Fin n) :
      (∑ b:Bool,positiveWeight δ A (.inr ((i,j),b))*
        B (positiveDirection v (.inr ((i,j),b))) (positiveDirection v (.inr ((i,j),b))))=
      (δ/2)*(H i i+H j j)+(off i j/2)*(H i j+H j i) := by
    rw [Fintype.sum_bool]
    change ((δ+off i j)/4)*B (v i+v j) (v i+v j)+
      ((δ-off i j)/4)*B (v i-v j) (v i-v j)=_
    exact direction_pair_expand B (v i) (v j) δ (off i j)
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp_rw [hPair]
  rw [Fintype.sum_prod_type]
  change (∑ i,(A i i-(n:ℝ)*δ)*H i i)+
    (∑ i,∑ j,((δ/2)*(H i i+H j j)+(off i j/2)*(H i j+H j i)))=_
  have hd1:(∑ i:Fin n,∑ j:Fin n,(δ/2)*H i i)=(n:ℝ)*(δ/2)*∑ i,H i i:=by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hd2:(∑ i:Fin n,∑ j:Fin n,(δ/2)*H j j)=(n:ℝ)*(δ/2)*∑ i,H i i:=by
    rw [Finset.sum_comm,hd1]
  have ho:(∑ i:Fin n,∑ j:Fin n,(off i j/2)*H j i)=
      ∑ i:Fin n,∑ j:Fin n,(off i j/2)*H i j:=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hOff]
  have hdiag:(∑ i:Fin n,(A i i-(n:ℝ)*δ)*H i i)=
      (∑ i,A i i*H i i)-(n:ℝ)*δ*∑ i,H i i:=by
    simp only [sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
  have hsplit:(∑ i:Fin n,∑ j:Fin n,A i j*H i j)=
      (∑ i,A i i*H i i)+∑ i:Fin n,∑ j:Fin n,off i j*H i j:=by
    have he (i j:Fin n):A i j*H i j=(if i=j then A i i*H i i else 0)+off i j*H i j:=by
      by_cases h:i=j
      · subst j;simp [off,offDiagonal]
      · simp [off,offDiagonal,h]
    calc
      _=∑ i:Fin n,∑ j:Fin n,((if i=j then A i i*H i i else 0)+off i j*H i j):=by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact he i j
      _=_:=by simp [Finset.sum_add_distrib]
  simp only [mul_add,Finset.sum_add_distrib]
  rw [hd1,hd2,ho,hdiag,hsplit]
  have hhalf:(∑ i:Fin n,∑ j:Fin n,(off i j/2)*H i j)=
       (∑ i:Fin n,∑ j:Fin n,off i j*H i j)/2:=by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hhalf]
  ring

end YauGap.Rotation
