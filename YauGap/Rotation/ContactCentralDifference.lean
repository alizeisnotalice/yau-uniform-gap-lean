module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Central second differences of touching functions.  The exact
one-dimensional Taylor identity permits using one smooth upper support
per point, without any twice-differentiability theorem for the minimum. -/

@[expose] public noncomputable section
open Set Filter Function
open scoped Topology ContDiff
namespace YauGap.Rotation

def scalarCentralDiff (f:ℝ→ℝ) (h:ℝ) : ℝ :=
  (f h+f (-h)-2*f 0)/h^2

private theorem first_taylor_at_zero {f:ℝ→ℝ} {h:ℝ}
    (hh:h≠0) (hf:ContDiff ℝ 2 f) :
    taylorWithinEval f 1 (uIcc 0 h) 0 h=f 0+h*deriv f 0 := by
  have hUD:=uniqueDiffOn_uIcc (show (0:ℝ)≠h from Ne.symm hh)
  have hU:=hUD 0 (left_mem_uIcc : (0:ℝ)∈uIcc 0 h)
  rw [taylorWithinEval_succ,taylor_within_zero_eval]
  rw [iteratedDerivWithin_one,((hf.differentiable (by norm_num)) 0).derivWithin hU]
  norm_num

theorem scalarCentralDiff_eq_average {f:ℝ→ℝ} (hf:ContDiff ℝ 2 f)
    {h:ℝ} (hh:0<h) :
    ∃ a∈Ioo (0:ℝ) h,∃ b∈Ioo (-h) 0,
      scalarCentralDiff f h=(iteratedDeriv 2 f a+iteratedDeriv 2 f b)/2 := by
  obtain ⟨a,ha,he⟩:=taylor_mean_remainder_lagrange_iteratedDeriv
    (n:=1) (x₀:=0) (x:=h) (Ne.symm hh.ne') hf.contDiffOn
  obtain ⟨b,hb,hf'⟩:=taylor_mean_remainder_lagrange_iteratedDeriv
    (n:=1) (x₀:=0) (x:= -h) (by linarith) hf.contDiffOn
  rw [uIoo_of_le hh.le] at ha
  rw [uIoo_of_ge (by linarith : -h≤0)] at hb
  rw [first_taylor_at_zero hh.ne' hf] at he
  rw [first_taylor_at_zero (neg_ne_zero.mpr hh.ne') hf] at hf'
  norm_num only [sub_zero, Nat.reduceAdd, Nat.factorial_succ, Nat.factorial_zero,
    Nat.reduceMul,Nat.cast_ofNat,neg_sq] at he hf'
  refine ⟨a,ha,b,hb,?_⟩
  have hz : h^2≠0:=pow_ne_zero _ hh.ne'
  unfold scalarCentralDiff
  apply (div_eq_iff hz).2
  linarith [he,hf']

theorem scalarCentralDiff_tendsto {f:ℝ→ℝ} (hf:ContDiff ℝ 2 f) :
    Tendsto (scalarCentralDiff f) (𝓝[>] (0:ℝ)) (𝓝 (iteratedDeriv 2 f 0)) := by
  have hC : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 (by norm_num)
  rw [Metric.tendsto_nhds] 
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩:=Metric.continuousAt_iff.mp hC.continuousAt ε hε
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
  obtain ⟨a,ha,b,hb,he⟩:=scalarCentralDiff_eq_average hf hh.1
  have hA:dist a 0 <δ:=by
    rw [Real.dist_eq,sub_zero,abs_of_pos ha.1]
    exact ha.2.trans hh.2
  have hB:dist b 0 <δ:=by
    rw [Real.dist_eq,sub_zero,abs_of_neg hb.2]
    linarith [hb.1,hh.2]
  have hAA:=hnear hA
  have hBB:=hnear hB
  simp only [Real.dist_eq] at hAA hBB
  rw [he,Real.dist_eq,show (iteratedDeriv 2 f a+iteratedDeriv 2 f b)/2-iteratedDeriv 2 f 0=
    ((iteratedDeriv 2 f a-iteratedDeriv 2 f 0)+(iteratedDeriv 2 f b-iteratedDeriv 2 f 0))/2 by ring,
    abs_div,abs_of_nonneg (by norm_num :0≤(2:ℝ))]
  apply (div_lt_iff₀ (by norm_num)).2
  linarith [abs_add_le (iteratedDeriv 2 f a-iteratedDeriv 2 f 0) (iteratedDeriv 2 f b-iteratedDeriv 2 f 0)]

theorem scalarCentralDiff_abs_le {f:ℝ→ℝ} (hf:ContDiff ℝ 2 f)
    {h C:ℝ} (hh:0<h) (hC:∀ s∈Icc (-h) h, |iteratedDeriv 2 f s|≤C) :
    |scalarCentralDiff f h|≤C := by
  obtain ⟨a,ha,b,hb,he⟩:=scalarCentralDiff_eq_average hf hh
  have hA:=hC a ⟨by linarith [ha.1],ha.2.le⟩
  have hB:=hC b ⟨hb.1.le,by linarith [hb.2]⟩
  rw [he,abs_div,abs_of_nonneg (by norm_num :0≤(2:ℝ))]
  apply (div_le_iff₀ (by norm_num)).2
  linarith [abs_add_le (iteratedDeriv 2 f a) (iteratedDeriv 2 f b)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def centralDiff (u:E→ℝ) (h:ℝ) (v x:E) : ℝ :=
  (u (x+h•v)+u (x-h•v)-2*u x)/h^2

def lineAt (x v:E) : ℝ →ᵃ[ℝ] E where
  toFun t:=x+t•v
  linear:=LinearMap.id.smulRight v
  map_vadd' p q:=by simp [add_smul,add_assoc,add_comm,add_left_comm]

theorem lineAt_apply (x v:E) (h:ℝ) : lineAt x v h=x+h•v := rfl
theorem lineAt_linear_one (x v:E) : (lineAt x v).linear 1=v := by simp [lineAt]

/-- Genuine Hessian contraction along an affine line. -/
theorem lineAt_second {u:E→ℝ} (hu:ContDiff ℝ 2 u) (x v:E) (t:ℝ) :
    iteratedDeriv 2 (u ∘ lineAt x v) t =
      iteratedFDeriv ℝ 2 u (lineAt x v t) ![v,v] := by
  let L:=lineAt x v
  have hd:=hu.differentiable (by norm_num)
  have hfd:Differentiable ℝ (fderiv ℝ u):=
    (hu.fderiv_right (m:=1) (by norm_num)).differentiable (by simp)
  have h1:deriv (u ∘ L)=fun s=>fderiv ℝ u (L s) v:=by
    funext s
    simpa [L,lineAt_linear_one] using ((hd (L s)).hasFDerivAt.comp_hasDerivAt s (show HasDerivAt (fun t:ℝ=>L t) v s by
      simpa [L,lineAt_apply] using (((hasDerivAt_id s).smul_const v).const_add x))).deriv
  rw [iteratedDeriv_succ,iteratedDeriv_one,h1,iteratedFDeriv_two_apply]
  have h2:=(hfd (L t)).hasFDerivAt.comp_hasDerivAt t (show HasDerivAt (fun r:ℝ=>L r) v t by
    simpa [L,lineAt_apply] using (((hasDerivAt_id t).smul_const v).const_add x))
  simpa [L,lineAt_linear_one] using (h2.clm_apply (hasDerivAt_const t v)).deriv

theorem centralDiff_eq_scalar (u:E→ℝ) (x v:E) (h:ℝ) :
    centralDiff u h v x=scalarCentralDiff (u ∘ lineAt x v) h := by
  simp [centralDiff,scalarCentralDiff,lineAt_apply,sub_eq_add_neg]

theorem centralDiff_tendsto {u:E→ℝ} (hu:ContDiff ℝ 2 u) (x v:E) :
    Tendsto (fun h=>centralDiff u h v x) (𝓝[>] (0:ℝ))
      (𝓝 (iteratedFDeriv ℝ 2 u x ![v,v])) := by
  have hline:ContDiff ℝ 2 (u ∘ lineAt x v):=hu.comp (show ContDiff ℝ 2 (lineAt x v : ℝ→E) by
    change ContDiff ℝ 2 (fun t:ℝ=>x+t•v); fun_prop)
  have H:=scalarCentralDiff_tendsto hline
  rw [lineAt_second hu x v 0,lineAt_apply,zero_smul,add_zero] at H
  simpa only [centralDiff_eq_scalar] using H

theorem centralDiff_abs_le {u:E→ℝ} (hu:ContDiff ℝ 2 u) (x v:E)
    {h C:ℝ} (hh:0<h) (hC:∀ s∈Icc (-h) h,
       |iteratedFDeriv ℝ 2 u (x+s•v) ![v,v]|≤C) :
    |centralDiff u h v x|≤C := by
  have hline:ContDiff ℝ 2 (u ∘ lineAt x v):=hu.comp (show ContDiff ℝ 2 (lineAt x v : ℝ→E) by
    change ContDiff ℝ 2 (fun t:ℝ=>x+t•v); fun_prop)
  rw [centralDiff_eq_scalar]
  apply scalarCentralDiff_abs_le hline hh
  intro s hs
  rw [lineAt_second hu x v s,lineAt_apply]
  exact hC s hs

end YauGap.Rotation
