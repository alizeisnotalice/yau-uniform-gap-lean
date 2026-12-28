module

public import YauGap.Rotation.ProjectorVariableActualCutoff
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry

namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Smooth denominator equal to the bump sum wherever one bump is one,
strictly positive on all nonnegative arguments. -/
def projectorVariableDenom (x:ℝ):ℝ:=x+1-Real.smoothTransition x

theorem projectorVariableDenom_pos {x:ℝ} (hx:0≤x):0<projectorVariableDenom x:=by
  by_cases h0:x=0
  · simp [h0,projectorVariableDenom]
  · unfold projectorVariableDenom
    linarith only [lt_of_le_of_ne hx (Ne.symm h0),Real.smoothTransition.le_one x]

theorem projectorVariableDenom_lower : ∃ d>0,∀x≥0,d≤projectorVariableDenom x := by
  have hc:Continuous projectorVariableDenom:=(continuous_id.add continuous_const).sub (show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).continuous
  obtain ⟨x,hx,hmin⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1)) hc.continuousOn
  let d:=min 1 (projectorVariableDenom x)
  have hd:0<d:=lt_min (by norm_num) (projectorVariableDenom_pos hx.1)
  refine ⟨d,hd,fun y hy=>?_⟩
  by_cases h:y≤1
  · exact (min_le_right _ _).trans (hmin ⟨hy,h⟩)
  · unfold projectorVariableDenom
    rw [Real.smoothTransition.one_of_one_le (le_of_lt (lt_of_not_ge h))]
    exact (min_le_left _ _).trans (by linarith only [lt_of_not_ge h])

/-- Actual quantitative subordinate smooth partition with exact sum one
where the inner patches cover, and total sum at most one everywhere. -/
theorem projectorVariable_actual_partition {d C:ℝ} (hd:0<d) (hd0:∀x≥0,d≤projectorVariableDenom x)
    (hC:0<C) (hC0:∀x,|deriv Real.smoothTransition x|≤C ∧ |deriv (deriv Real.smoothTransition) x|≤C)
    {ι:Type*} (I:Finset ι)
    (p:ι → V → ℝ) (S:ι → Set V) (hp:∀j,ContDiff ℝ ∞ (p j))
    {r K:ℝ} (hr:0<r) (hK:0≤K) (N:ℕ)
    (hRange:∀j∈I,∀q,p j q∈Icc (0:ℝ) 1)
    (hSupp:∀j∈I,tsupport (p j)⊆S j)
    (hOverlap:∀q,((I.filter fun j=>q∈S j).card)≤N)
    (hDer:∀j∈I,∀q,‖fderiv ℝ (p j) q‖≤K/r) :
    let D:=K/d+(1+C)*(N:ℝ)*K/d^2
    ∃χ:ι → V → ℝ,(∀j,ContDiff ℝ ∞ (χ j)) ∧
      (∀j∈I,∀q,χ j q∈Icc (0:ℝ) 1) ∧ (∀j∈I,tsupport (χ j)⊆S j) ∧
      (∀q,∑ j∈I,χ j q≤1) ∧ (∀q,(∃j∈I,p j q=1) → ∑ j∈I,χ j q=1) ∧
      ∀j∈I,∀q,‖fderiv ℝ (χ j) q‖≤D/r := by
  let T q:=∑ j∈I,p j q
  let S' q:=projectorVariableDenom (T q)
  let χ j q:=p j q/S' q
  intro D
  have hT0 q:0≤T q:=Finset.sum_nonneg fun j hj=>(hRange j hj q).1
  have hS0 q:0<S' q:=hd.trans_le (hd0 _ (hT0 q))
  have hSden q:T q≤S' q:=by dsimp [S',projectorVariableDenom];linarith only [Real.smoothTransition.le_one (T q)]
  have hTsm:ContDiff ℝ ∞ T:=ContDiff.sum fun j _=>hp j
  have hSsm:ContDiff ℝ ∞ S':=(hTsm.add contDiff_const).sub (Real.smoothTransition.contDiff.comp hTsm)
  have hχsm j:ContDiff ℝ ∞ (χ j):=(hp j).div hSsm fun q=>(hS0 q).ne'
  refine ⟨χ,hχsm,?_,?_,?_,?_,?_⟩
  · intro j hj q
    refine ⟨div_nonneg (hRange j hj q).1 (hS0 q).le,(div_le_one (hS0 q)).mpr ?_⟩
    exact (Finset.single_le_sum (fun k hk=>(hRange k hk q).1) hj).trans (hSden q)
  · intro j hj
    apply closure_minimal _ (isClosed_tsupport (p j)) |>.trans (hSupp j hj)
    intro q hq
    by_contra hn
    have hzero:p j q=0:=image_eq_zero_of_notMem_tsupport hn
    exact (mem_support.mp hq) (by simp [χ,hzero])
  · intro q
    change ∑ j∈I,p j q/S' q≤1
    rw [←Finset.sum_div]
    exact (div_le_one (hS0 q)).mpr (hSden q)
  · intro q h
    obtain ⟨j,hj,hjone⟩:=h
    have hT1:1≤T q:=hjone.symm.trans_le (Finset.single_le_sum (fun k hk=>(hRange k hk q).1) hj)
    have he:S' q=T q:=by dsimp [S',projectorVariableDenom];rw [Real.smoothTransition.one_of_one_le hT1];ring
    change ∑ j∈I,p j q/S' q=1
    rw [←Finset.sum_div,←show T q=∑ j∈I,p j q from rfl,he,div_self (by linarith only [hT1])]
  · intro j hj q
    let J:=I.filter fun k=>q∈S k
    have hTD:‖fderiv ℝ T q‖≤(N:ℝ)*K/r:=by
      rw [show fderiv ℝ T q=∑ k∈I,fderiv ℝ (p k) q from fderiv_fun_sum (fun k _=>(hp k).differentiable (by simp) q)]
      calc
        _≤∑ k∈I,‖fderiv ℝ (p k) q‖:=norm_sum_le _ _
        _=∑ k∈J,‖fderiv ℝ (p k) q‖:=by
          symm;apply Finset.sum_subset (Finset.filter_subset _ _)
          intro k hk hkJ
          have hOff:q∉tsupport (p k):=fun h=>hkJ (Finset.mem_filter.mpr ⟨hk,hSupp k hk h⟩)
          rw [fderiv_of_notMem_tsupport ℝ hOff,norm_zero]
        _≤∑ _k∈J,K/r:=Finset.sum_le_sum fun k hk=>hDer k (Finset.filter_subset _ _ hk) q
        _=(J.card:ℝ)*(K/r):=by simp
        _≤(N:ℝ)*(K/r):=mul_le_mul_of_nonneg_right (by exact_mod_cast hOverlap q) (div_nonneg hK hr.le)
        _=_:=by ring
    have hSD:fderiv ℝ S' q=fderiv ℝ T q-(deriv Real.smoothTransition (T q))•fderiv ℝ T q:=by
      have h1:HasFDerivAt (fun q=>T q+1) (fderiv ℝ T q) q:=((hTsm.differentiable (by simp) q).hasFDerivAt).add_const 1
      exact (h1.sub ((Real.smoothTransition.contDiff.differentiable_one (T q)).hasDerivAt.comp_hasFDerivAt q
        ((hTsm.differentiable (by simp) q).hasFDerivAt))).fderiv
    have hSDN:‖fderiv ℝ S' q‖≤(1+C)*(N:ℝ)*K/r:=by
      rw [hSD]
      calc
        _≤‖fderiv ℝ T q‖+‖deriv Real.smoothTransition (T q)•fderiv ℝ T q‖:=norm_sub_le _ _
        _≤((N:ℝ)*K/r)+C*((N:ℝ)*K/r):=by
          rw [norm_smul,Real.norm_eq_abs]
          exact add_le_add hTD (mul_le_mul (hC0 (T q)).1 hTD (norm_nonneg _) hC.le)
        _=_:=by ring
    have hInv:(S' q)⁻¹≤d⁻¹:=by simpa only [one_div] using one_div_le_one_div_of_le hd (hd0 _ (hT0 q))
    have hDiff : fderiv ℝ (χ j) q=(S' q)⁻¹•fderiv ℝ (p j) q-
        (p j q/(S' q)^2)•fderiv ℝ S' q:=by
      have hi:HasFDerivAt (fun y=> (S' y)⁻¹) (-((S' q)^2)⁻¹•fderiv ℝ S' q) q:=
        (hasDerivAt_inv (hS0 q).ne').comp_hasFDerivAt q ((hSsm.differentiable (by simp) q).hasFDerivAt)
      have h:=((hp j).differentiable (by simp) q).hasFDerivAt.mul hi
      have he:=h.fderiv
      change fderiv ℝ (fun y=>p j y*(S' y)⁻¹) q=_ at he
      rw [show χ j = (fun y=>p j y*(S' y)⁻¹) from funext fun y=>div_eq_mul_inv _ _,he]
      apply ContinuousLinearMap.ext
      intro v
      change p j q*(-((S' q)^2)⁻¹*fderiv ℝ S' q v)+(S' q)⁻¹*fderiv ℝ (p j) q v=
        (S' q)⁻¹*fderiv ℝ (p j) q v-(p j q/(S' q)^2)*fderiv ℝ S' q v
      field_simp [(hS0 q).ne'];ring
    rw [hDiff]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hS0 q).le),
      Real.norm_of_nonneg (div_nonneg (hRange j hj q).1 (sq_nonneg _))]
    have hRatio:p j q/(S' q)^2≤1/d^2:=by
      exact (div_le_div_of_nonneg_right (hRange j hj q).2 (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hd)
          (pow_le_pow_left₀ hd.le (hd0 _ (hT0 q)) 2))
    calc
      _≤d⁻¹*(K/r)+(1/d^2)*((1+C)*(N:ℝ)*K/r):=
        add_le_add (mul_le_mul hInv (hDer j hj q) (norm_nonneg _) (inv_nonneg.mpr hd.le))
          (mul_le_mul hRatio hSDN (norm_nonneg _) (by positivity))
      _=_:=by dsimp [D]; ring

end YauGap.Rotation
