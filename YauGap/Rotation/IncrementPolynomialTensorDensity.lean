module
public import YauGap.Rotation.IncrementPolynomialTensorScalar
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import YauGap.Limit.ActualIncrementDivergencePairing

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
local notation "e" => EuclideanSpace.basisFun I ℝ

def incrementTensorRestrict (A:V→T)(hA:Continuous A):C(S,T):=
  ⟨A∘Subtype.val,hA.comp continuous_subtypeVal⟩

def IncrementPolynomialTensor (A:V→T)(hA:ContDiff ℝ ∞ A):Prop:=
  ∀i:I,roundRestrict (fun q=>A q i)
    ((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp hA.continuous)∈powerSpan (zonalLinear n).range

def incrementPolynomialTensorLp (A:V→T)(hA:ContDiff ℝ ∞ A):Lp T 2 ρ:=
  ContinuousMap.toLp 2 ρ ℝ (incrementTensorRestrict A hA.continuous)

theorem incrementPolynomialTensorLp_ae (A:V→T)(hA:ContDiff ℝ ∞ A):
    (incrementPolynomialTensorLp A hA:S→T)=ᵐ[ρ] fun x:S=>A x:=
  ContinuousMap.coeFn_toLp (𝕜:=ℝ) ρ _

theorem increment_tensor_basis_sum (x:T): ∑ i:I,x i • e i=x:=by
  simpa only [EuclideanSpace.basisFun_repr] using ((EuclideanSpace.basisFun I ℝ).sum_repr x)

theorem increment_tensor_scalar_synthesis (a:I→SmoothSphereTests n):
    let A(q:V):T:=∑ i:I,(a i).val q • e i;
    ∃ hA:ContDiff ℝ ∞ A, (∀i,roundRestrict (fun q=>A q i)
        ((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp hA.continuous)=incrementSmoothRestrict n (a i)):=by
  dsimp only
  have hs:ContDiff ℝ ∞ (fun q:V=>∑ i:I,(a i).val q • e i):=
    ContDiff.sum fun i _=>(SmoothSphereTests.smooth (a i)).smul contDiff_const
  refine ⟨hs,fun i=>?_⟩
  ext q
  change (∑ j:I,(a j).val q.val • e j) i=(a i).val q.val
  change (EuclideanSpace.proj (𝕜:=ℝ) i) (∑ j:I,(a j).val q.val • e j)=_
  rw [map_sum]
  simp_rw [map_smul,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [EuclideanSpace.basisFun_apply,EuclideanSpace.proj]
  · intro j _ hji
    simp [EuclideanSpace.basisFun_apply,EuclideanSpace.proj,hji,Ne.symm hji]
  · simp

/-- Every tensor polynomial obtained by finite coordinate synthesis is
a genuine smooth ambient function with each component in the prescribed
scalar power span. Such functions approximate every continuous tensor
map uniformly on the round sphere. -/
theorem increment_polynomial_tensor_uniform_approx (g:C(S,T)):
    ∃ (A:ℕ→V→T)(hA:∀j,ContDiff ℝ ∞ (A j)),
      (∀j,IncrementPolynomialTensor (A j) (hA j)) ∧
      Tendsto (fun j=>incrementTensorRestrict (A j) (hA j).continuous) atTop (𝓝 g):=by
  let gI(i:I):C(S,ℝ):=⟨fun x=>g x i,(EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp g.continuous⟩
  choose a hPoly hlim using fun i=>increment_polynomial_scalar_approx (gI i)
  let A(j:ℕ)(q:V):T:=∑ i:I,(a i j).val q • e i
  have hA(j:ℕ):ContDiff ℝ ∞ (A j):=
    ContDiff.sum fun i _=>(SmoothSphereTests.smooth (a i j)).smul contDiff_const
  have hCoord(j:ℕ)(i:I):roundRestrict (fun q=>A j q i)
      ((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp (hA j).continuous)=incrementSmoothRestrict n (a i j):=by
    ext q
    change (EuclideanSpace.proj (𝕜:=ℝ) i) (∑ l:I,(a l j).val q.val • e l)=(a i j).val q.val
    rw [map_sum]
    simp_rw [map_smul,smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp [EuclideanSpace.basisFun_apply,EuclideanSpace.proj]
    · intro l _ hli
      simp [EuclideanSpace.basisFun_apply,EuclideanSpace.proj,hli,Ne.symm hli]
    · simp
  refine ⟨A,hA,fun j i=>by rw [hCoord];exact hPoly i j,?_⟩
  have hBound(j:ℕ):‖incrementTensorRestrict (A j) (hA j).continuous-g‖≤
      ∑ i:I,‖incrementSmoothRestrict n (a i j)-gI i‖:=by
    apply (ContinuousMap.norm_le _ (Finset.sum_nonneg fun i _=>norm_nonneg _)).mpr
    intro x
    change ‖A j x-g x‖≤_
    have hEq:A j x-g x=∑i:I,((a i j).val x.val-g x i) • e i:=by
      calc
        _=(∑i:I,(a i j).val x.val • e i)-(∑i:I,g x i • e i):=by rw [increment_tensor_basis_sum]
        _=_:=by rw [←Finset.sum_sub_distrib];apply Finset.sum_congr rfl;intro i _;rw [sub_smul]
    rw [hEq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _=>?_)
    rw [norm_smul,OrthonormalBasis.norm_eq_one,mul_one]
    have hNear:‖(incrementSmoothRestrict n (a i j)-gI i) x‖≤
      ‖incrementSmoothRestrict n (a i j)-gI i‖:=(incrementSmoothRestrict n (a i j)-gI i).norm_coe_le_norm x
    exact hNear
  have hZeroAll(s:Finset I):Tendsto (fun j=>∑i∈s,‖incrementSmoothRestrict n (a i j)-gI i‖) atTop (𝓝 0):=by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (tendsto_const_nhds (x:=(0:ℝ)))
    | @insert i s hi ih =>
      have hi':Tendsto (fun j=>‖incrementSmoothRestrict n (a i j)-gI i‖) atTop (𝓝 0):=by
        simpa only [sub_self,norm_zero] using ((hlim i).sub (tendsto_const_nhds (x:=gI i))).norm
      simpa only [Finset.sum_insert hi,add_zero] using hi'.add ih
  have hZero:=hZeroAll Finset.univ
  exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm hBound hZero)

end YauGap.Rotation
