module

public import YauGap.Rotation.ContactWeakPairing
public import YauGap.Contacts.Calculus

/-! Fixed-contact central difference over a genuine local segment. The
upper bound uses only compact fixed-chart derivative bounds and positive
chord separation, never bounds uniform in the varying hypersurface. -/
@[expose] public noncomputable section
open YauGap Geometry Set Filter Function
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation

private theorem first_taylor_local {f:ℝ→ℝ} {h:ℝ}
    (hh:h≠0) (hf:DifferentiableAt ℝ f 0) :
    taylorWithinEval f 1 (uIcc 0 h) 0 h=f 0+h*deriv f 0 := by
  have hUD:=uniqueDiffOn_uIcc (show (0:ℝ)≠h from Ne.symm hh)
  have hU:=hUD 0 (left_mem_uIcc : (0:ℝ)∈uIcc 0 h)
  rw [taylorWithinEval_succ,taylor_within_zero_eval,iteratedDerivWithin_one,hf.derivWithin hU]
  norm_num

theorem scalarCentralDiff_abs_le_local {f:ℝ→ℝ} {h C:ℝ} (hh:0<h)
    (hf:∀ s∈Icc (-h) h,ContDiffAt ℝ 2 f s)
    (hC:∀ s∈Icc (-h) h,|iteratedDeriv 2 f s|≤C) :
    |scalarCentralDiff f h|≤C := by
  have hpos:ContDiffOn ℝ 2 f (uIcc 0 h):=by
    intro s hs
    rw [uIcc_of_le hh.le] at hs
    exact (hf s ⟨by linarith [hs.1],hs.2⟩).contDiffWithinAt
  have hneg:ContDiffOn ℝ 2 f (uIcc 0 (-h)):=by
    intro s hs
    rw [uIcc_of_ge (by linarith : -h≤0)] at hs
    exact (hf s ⟨hs.1,by linarith [hs.2]⟩).contDiffWithinAt
  have h0: DifferentiableAt ℝ f 0:=(hf 0 (by constructor <;> linarith)).differentiableAt (by norm_num)
  obtain ⟨a,ha,he⟩:=taylor_mean_remainder_lagrange_iteratedDeriv
    (n:=1) (x₀:=0) (x:=h) (Ne.symm hh.ne') hpos
  obtain ⟨b,hb,hf'⟩:=taylor_mean_remainder_lagrange_iteratedDeriv
    (n:=1) (x₀:=0) (x:=-h) (by linarith) hneg
  rw [uIoo_of_le hh.le] at ha
  rw [uIoo_of_ge (by linarith : -h≤0)] at hb
  rw [first_taylor_local hh.ne' h0] at he
  rw [first_taylor_local (neg_ne_zero.mpr hh.ne') h0] at hf'
  norm_num only [sub_zero,Nat.reduceAdd,Nat.factorial_succ,Nat.factorial_zero,Nat.reduceMul,Nat.cast_ofNat,neg_sq] at he hf'
  have haverage:scalarCentralDiff f h=(iteratedDeriv 2 f a+iteratedDeriv 2 f b)/2:=by
    unfold scalarCentralDiff
    apply (div_eq_iff (pow_ne_zero _ hh.ne')).2
    linarith [he,hf']
  rw [haverage,abs_div,abs_of_nonneg (by norm_num :0≤(2:ℝ))]
  have hA:=hC a ⟨by linarith [ha.1],ha.2.le⟩
  have hB:=hC b ⟨hb.1.le,by linarith [hb.2]⟩
  apply (div_le_iff₀ (by norm_num)).2
  linarith [abs_add_le (iteratedDeriv 2 f a) (iteratedDeriv 2 f b)]

variable {E':Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

theorem lineAt_second_local {u:E'→ℝ} (x v:E') (t:ℝ)
    (hu:ContDiffAt ℝ 2 u (x+t•v)) :
    iteratedDeriv 2 (u ∘ lineAt x v) t =
       iteratedFDeriv ℝ 2 u (lineAt x v t) ![v,v] := by
  let L:=lineAt x v
  have hL (s:ℝ) : HasDerivAt (fun r:ℝ=>L r) v s := by
    simpa [L,lineAt_apply] using (((hasDerivAt_id s).smul_const v).const_add x)
  have hLC:ContinuousAt (fun r:ℝ=>L r) t:=(hL t).continuousAt
  have h1:deriv (u ∘ L)=ᶠ[𝓝 t] fun s=>fderiv ℝ u (L s) v:=by
    have H:∀ᶠ s in 𝓝 t,ContDiffAt ℝ 2 u (L s):=
       hLC.eventually (show ∀ᶠ z in 𝓝 (L t),ContDiffAt ℝ 2 u z by
        exact hu.eventually (by norm_num))
    filter_upwards [H] with s hs
    exact ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hL s)).deriv
  have hfd:DifferentiableAt ℝ (fderiv ℝ u) (L t):=
    (hu.fderiv_right (m:=1) (by norm_num)).differentiableAt (by simp)
  rw [iteratedDeriv_succ,iteratedDeriv_one,h1.deriv_eq,iteratedFDeriv_two_apply]
  have h2:=hfd.hasFDerivAt.comp_hasDerivAt t (hL t)
  simpa [L,lineAt_linear_one] using (h2.clm_apply (hasDerivAt_const t v)).deriv

theorem centralDiff_abs_le_local {u:E'→ℝ} (x v:E') {h C:ℝ} (hh:0<h)
    (hu:∀ s∈Icc (-h) h,ContDiffAt ℝ 2 u (x+s•v))
    (hC:∀ s∈Icc (-h) h,|iteratedFDeriv ℝ 2 u (x+s•v) ![v,v]|≤C) :
    |centralDiff u h v x|≤C := by
  rw [centralDiff_eq_scalar]
  apply scalarCentralDiff_abs_le_local hh
  · intro s hs
    have hL:ContDiff ℝ 2 (lineAt x v : ℝ→E'):=by
      change ContDiff ℝ 2 (fun t:ℝ=>x+t•v)
      fun_prop
    exact (hu s hs).comp s hL.contDiffAt
  · intro s hs
    rw [lineAt_second_local x v s (hu s hs),lineAt_apply]
    exact hC s hs

variable {n:ℕ}

theorem fixedContact_hessian_abs_bound {X:E n→E (n+2)} {z:E n} {y:E (n+2)} (v:E n)
    (hX:ContDiffAt ℝ 2 X z) {d B1 B2:ℝ} (hd:0<d)
    (hr:d≤‖X z-y‖) (h1:‖fderiv ℝ X z v‖≤B1) (h2:‖localSecond X z v v‖≤B2) :
    |iteratedFDeriv ℝ 2 (fun q=>Real.log ‖X q-y‖) z ![v,v]|≤3*B1^2/d^2+B2/d := by
  have hn:0<‖X z-y‖:=hd.trans_le hr
  have he:X z≠y:=by
    intro H;rw [H,sub_self,norm_zero] at hn;exact (lt_irrefl _ hn)
  have hb1:0≤B1:=(norm_nonneg _).trans h1
  have hb2:0≤B2:=(norm_nonneg _).trans h2
  rw [iteratedFDeriv_two_apply,show ![v,v] 0=v by rfl,show ![v,v] 1=v by rfl,
      ←localSecond,Contacts.fixed_contact_second hX he v]
  let r:=‖X z-y‖
  let a:=fderiv ℝ X z v
  let b:=localSecond X z v v
  have hA:‖a‖^2/r^2≤B1^2/d^2:=by
    apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) h1 2)
        (by positivity) (pow_le_pow_left₀ hd.le hr 2)
  have hI:|⟪X z-y,a⟫_ℝ|≤r*B1:=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h1 hn.le)
  have hI2:2*⟪X z-y,a⟫_ℝ^2/r^4≤2*B1^2/d^2:=by
    calc
      _≤2*(r*B1)^2/r^4:=by
        rw [←sq_abs ⟪X z-y,a⟫_ℝ]
        gcongr
      _=2*B1^2/r^2:=by field_simp [hn.ne'] <;> ring
      _≤2*B1^2/d^2:=by gcongr
  have hB:|⟪X z-y,b⟫_ℝ|/r^2≤B2/d:=by
    calc
      _≤r*B2/r^2:=by gcongr <;> exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h2 hn.le)
      _=B2/r:=by field_simp [hn.ne'] <;> ring
      _≤B2/d:=by gcongr
  change |‖a‖^2/r^2-2*⟪X z-y,a⟫_ℝ^2/r^4+⟪X z-y,b⟫_ℝ/r^2|≤_
  calc
    _≤|‖a‖^2/r^2|+|2*⟪X z-y,a⟫_ℝ^2/r^4|+|⟪X z-y,b⟫_ℝ/r^2|:=
       (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _=‖a‖^2/r^2+2*⟪X z-y,a⟫_ℝ^2/r^4+|⟪X z-y,b⟫_ℝ|/r^2:=by
       rw [abs_of_nonneg (by positivity :0≤‖a‖^2/r^2),
        abs_of_nonneg (by positivity :0≤2*⟪X z-y,a⟫_ℝ^2/r^4),show |⟪X z-y,b⟫_ℝ/r^2|=|⟪X z-y,b⟫_ℝ|/r^2 by rw [abs_div,abs_of_nonneg (sq_nonneg r)]]
    _≤ B1^2/d^2+2*B1^2/d^2+B2/d:=add_le_add (add_le_add hA hI2) hB
    _=_:=by ring

end YauGap.Rotation
