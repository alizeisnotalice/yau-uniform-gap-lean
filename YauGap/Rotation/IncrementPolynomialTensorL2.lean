module
public import YauGap.Rotation.IncrementPolynomialTensorDensity
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace BigOperators ENNReal
open YauGap.Geometry YauGap.Hodge YauGap.Limit
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "T" => CovariantTensor n
local notation "I" => (Fin (n+2)×Fin (n+2))
local notation "ρ" => sphericalProbability V

def incrementPolynomialTensorSet (d:ℕ):Set (Lp (CovariantTensor d) 2 (sphericalProbability (LocalAmbient d))):=
  {v|∃(A:LocalAmbient d→CovariantTensor d)(hA:ContDiff ℝ ∞ A),IncrementPolynomialTensor A hA ∧ v=incrementPolynomialTensorLp A hA}

theorem increment_polynomial_tensor_L2_dense :
    Dense (incrementPolynomialTensorSet n):=by
  have hC:∀ g:C(S,T),ContinuousMap.toLp 2 ρ ℝ g∈closure (incrementPolynomialTensorSet n):=by
    intro g
    obtain ⟨A,hA,hP,hlim⟩:=increment_polynomial_tensor_uniform_approx g
    have h:=((ContinuousMap.toLp (E:=T) 2 ρ ℝ).continuous.tendsto g).comp hlim
    apply isClosed_closure.mem_of_tendsto h
    exact Eventually.of_forall fun j=>subset_closure ⟨A j,hA j,hP j,rfl⟩
  have hDense:DenseRange (ContinuousMap.toLp (E:=T) 2 ρ ℝ):=
    ContinuousMap.toLp_denseRange T ρ ℝ (by decide : (2:ℝ≥0∞)≠⊤)
  intro z
  apply closure_minimal _ isClosed_closure (hDense z)
  rintro _ ⟨g,rfl⟩
  exact hC g

theorem increment_polynomial_tensor_L2_approx (v:Lp T 2 ρ):
    ∃ (A:ℕ→V→T)(hA:∀j,ContDiff ℝ ∞ (A j)),
      (∀j,IncrementPolynomialTensor (A j) (hA j)) ∧
      Tendsto (fun j=>incrementPolynomialTensorLp (A j) (hA j)) atTop (𝓝 v):=by
  obtain ⟨q,hq,hlim⟩:=mem_closure_iff_seq_limit.mp (increment_polynomial_tensor_L2_dense (n:=n) v)
  change ∀j,∃(A:V→T)(hA:ContDiff ℝ ∞ A),IncrementPolynomialTensor A hA ∧
    q j=incrementPolynomialTensorLp A hA at hq
  choose A hA hp he using hq
  exact ⟨A,hA,hp,hlim.congr he⟩

theorem increment_polynomial_tensor_scalar_map {A:V→T}(hA:ContDiff ℝ ∞ A)
    (hp:IncrementPolynomialTensor A hA)(L:T→L[ℝ]ℝ):
    roundRestrict (fun q=>L (A q)) (L.continuous.comp hA.continuous)∈powerSpan (zonalLinear n).range:=by
  let e:=EuclideanSpace.basisFun I ℝ
  let b(i:I):C(S,ℝ):=roundRestrict (fun q=>A q i)
    ((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp hA.continuous)
  have he:roundRestrict (fun q=>L (A q)) (L.continuous.comp hA.continuous)=
      ∑i:I,L (e i) • b i:=by
    ext x
    change L (A x)= (∑i:I,L (e i) • b i) x
    rw [ContinuousMap.sum_apply]
    conv_lhs => rw [←increment_tensor_basis_sum (A x.val),map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    change A x.val i * L (e i)=L (e i)*A x.val i
    ring
  rw [he]
  exact Submodule.sum_mem _ fun i _=>Submodule.smul_mem _ _ (hp i)

theorem increment_polynomial_tensor_linear_map {A:V→T}(hA:ContDiff ℝ ∞ A)
    (hp:IncrementPolynomialTensor A hA)(L:T→L[ℝ]T):
    IncrementPolynomialTensor (fun q=>L (A q)) (L.contDiff.comp hA):=by
  intro i
  exact increment_polynomial_tensor_scalar_map hA hp ((EuclideanSpace.proj (𝕜:=ℝ) i).comp L)

theorem increment_polynomial_tensor_smul {A:V→T}(hA:ContDiff ℝ ∞ A)
    (hp:IncrementPolynomialTensor A hA)(a:ℝ):
    IncrementPolynomialTensor (fun q=>a • A q) ((contDiff_const (c:=a)).smul hA):=by
  intro i
  have he:roundRestrict (fun q=> (a • A q) i)
      ((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp ((contDiff_const (c:=a)).smul hA).continuous)=
      a • roundRestrict (fun q=>A q i) ((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp hA.continuous):=by
    ext q;rfl
  rw [he]
  exact Submodule.smul_mem _ _ (hp i)

theorem incrementPolynomialTensorLp_smul {A:V→T}(hA:ContDiff ℝ ∞ A)(a:ℝ):
    incrementPolynomialTensorLp (fun q=>a • A q) ((contDiff_const (c:=a)).smul hA)=a • incrementPolynomialTensorLp A hA:=by
  unfold incrementPolynomialTensorLp
  rw [←map_smul]
  congr 1

end YauGap.Rotation
