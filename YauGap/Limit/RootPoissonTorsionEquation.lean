module
public import YauGap.Limit.RootPoissonTorsionODE

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff Interval
namespace YauGap.Limit

/-- Elementary exact integration by parts in the substituted variable. -/
theorem rootTorsion_integrand_s_derivative (n:ℕ){t s:ℝ}(ht:t<1)(hs:s∈Icc (0:ℝ) 1):
    HasDerivAt (fun z=>z^(n+1)*(1-t*z^2)^(((n:ℝ)-1)/2))
      ((((n:ℝ)+1)/2)*rootTorsionIntegrand n t s+t*rootTorsionIntegrandDeriv n t s) s:=by
  have hbase : HasDerivAt (fun z:ℝ=>1-t*z^2) (-t*(2*s)) s:=by
    convert (hasDerivAt_const s (1:ℝ)).sub (((hasDerivAt_id s).pow 2).const_mul t) using 1
    · funext z; simp only [Pi.sub_apply,Pi.pow_apply,id_eq]
    · simp [id_eq]
  have hP:=hbase.rpow_const (p:=((n:ℝ)-1)/2) (Or.inl (rootTorsionBase_pos ht hs).ne')
  have hS:HasDerivAt (fun z:ℝ=>z^(n+1)) ((n+1:ℕ)*s^n) s:=by
    convert (hasDerivAt_id s).pow (n+1) using 1
    · funext z; simp only [Pi.pow_apply,id_eq]
    · simp [id_eq]
  convert hS.mul hP using 1
  unfold rootTorsionIntegrand rootTorsionIntegrandDeriv
  push_cast
  rw [pow_succ]
  ring

theorem rootTorsion_integral_identity (n:ℕ){t:ℝ}(ht:t<1):
    (((n:ℝ)+1)/2)*rootTorsionI n t+t*(∫ s in Icc (0:ℝ) 1,rootTorsionIntegrandDeriv n t s)=
      (1-t)^(((n:ℝ)-1)/2) := by
  let F:=rootTorsionIntegrand n t
  let F':=rootTorsionIntegrandDeriv n t
  have hF : ContinuousOn F (Icc 0 1):=(rootTorsionIntegrand_smooth n).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun s hs=>⟨ht,hs⟩)
  have hF' : ContinuousOn F' (Icc 0 1):=(rootTorsionIntegrandDeriv_cont n).comp
    (continuous_const.prodMk continuous_id).continuousOn (fun s hs=>⟨ht,hs⟩)
  have hI:IntervalIntegrable (fun s=>(((n:ℝ)+1)/2)*F s+t*F' s) volume 0 1:=
    (((hF.const_mul _).add (hF'.const_mul _)).mono (by rw[uIcc_of_le zero_le_one])).intervalIntegrable
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs=>rootTorsion_integrand_s_derivative n ht (by simpa [uIcc_of_le zero_le_one] using hs)) hI
  have h1:(1:ℝ)^(n+1)*(1-t*1^2)^(((n:ℝ)-1)/2)=(1-t)^(((n:ℝ)-1)/2):=by simp
  have h0:(0:ℝ)^(n+1)*(1-t*0^2)^(((n:ℝ)-1)/2)=0:=by simp
  have hFi : IntervalIntegrable F volume 0 1 := (hF.mono (by rw[uIcc_of_le zero_le_one])).intervalIntegrable
  have hFpi : IntervalIntegrable F' volume 0 1 := (hF'.mono (by rw[uIcc_of_le zero_le_one])).intervalIntegrable
  rw [h1,h0,sub_zero,intervalIntegral.integral_add (hFi.const_mul _) (hFpi.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,←integral_Icc_eq_integral_Ioc,←integral_Icc_eq_integral_Ioc] at H
  exact H

theorem rootTorsionD_derivative (n:ℕ){t:ℝ}(ht:t<1):
    HasDerivAt (rootTorsionD n)
      ((((n:ℝ)+1)/2)*(1-t)^(-((n:ℝ)+1)/2-1)*rootTorsionI n t+
       (1-t)^(-((n:ℝ)+1)/2)*(∫s in Icc (0:ℝ) 1,rootTorsionIntegrandDeriv n t s)) t:=by
  have hd:HasDerivAt (fun z:ℝ=>1-z) (-1) t:=by
    convert (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t) using 1
    · funext z; simp only [Pi.sub_apply,id_eq]
    · norm_num
  have hp:=hd.rpow_const (p:=-((n:ℝ)+1)/2) (Or.inl (sub_pos.mpr ht).ne')
  convert hp.mul (rootTorsionI_derivative n ht) using 1 <;> first | rfl | (rw [show (-1:ℝ)*(-(↑n+1)/2)=(↑n+1)/2 by ring])

/-- The zonal ODE solved exactly all the way to the antipode t=0. -/
theorem rootTorsion_ode (n:ℕ){t:ℝ}(ht:t<1):
    t*(1-t)*deriv (rootTorsionD n) t+(((n:ℝ)+1)/2)*(1-2*t)*rootTorsionD n t=1:=by
  let a:=((n:ℝ)+1)/2
  let b:=((n:ℝ)-1)/2
  let I:=rootTorsionI n t
  let J:=∫s in Icc (0:ℝ) 1,rootTorsionIntegrandDeriv n t s
  let q:=1-t
  have hq:0<q:=sub_pos.mpr ht
  have hIJ:a*I+t*J=q^b:=rootTorsion_integral_identity n ht
  rw [(rootTorsionD_derivative n ht).deriv,rootTorsionD]
  rw [show -((n:ℝ)+1)/2= -a by unfold a;ring]
  change t*q*(a*q^(-a-1)*I+q^(-a)*J)+a*(1-2*t)*(q^(-a)*I)=1
  rw [Real.rpow_sub hq,Real.rpow_one]
  calc
    _=q*q^(-a)*(a*I+t*J):=by unfold q at *;field_simp [ne_of_gt hq];ring
    _=q*q^(-a)*q^b:=by rw[hIJ]
    _=q*q^(-a+b):=by rw[mul_assoc,←Real.rpow_add hq]
    _=1:=by
      have he:-a+b= -1:=by unfold a b;ring
      rw [he,Real.rpow_neg hq.le,Real.rpow_one,mul_inv_cancel₀ hq.ne']

end YauGap.Limit
