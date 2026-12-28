module
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff Interval
namespace YauGap.Limit

/-- Substitution u=s² removes the fractional endpoint weight of the
zonal Poisson primitive. This is smooth jointly at s=0 as well. -/
def rootTorsionIntegrand (n:ℕ)(t s:ℝ):ℝ:=2*s^n*(1-t*s^2)^(((n:ℝ)-1)/2)

def rootTorsionI (n:ℕ)(t:ℝ):ℝ:=∫ s in Icc (0:ℝ) 1,rootTorsionIntegrand n t s

def rootTorsionD (n:ℕ)(t:ℝ):ℝ:=(1-t)^(-((n:ℝ)+1)/2)*rootTorsionI n t

def rootTorsionPrimitive (n:ℕ)(t:ℝ):ℝ:=∫ z in 0..t,rootTorsionD n z

theorem rootTorsionBase_pos {t s:ℝ}(ht:t<1)(hs:s∈Icc (0:ℝ) 1):0<1-t*s^2:=by
  by_cases H:0≤t
  · have hss:s^2≤1:=by nlinarith[hs.1,hs.2]
    have h:=mul_le_mul_of_nonneg_left hss H
    nlinarith
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge H) (sq_nonneg s)]

theorem rootTorsionIntegrand_smooth (n:ℕ):ContDiffOn ℝ ∞ (Function.uncurry (rootTorsionIntegrand n)) (Iio (1:ℝ)×ˢ Icc (0:ℝ) 1):=by
  intro p hp
  have hp₀:0<1-p.1*p.2^2:=rootTorsionBase_pos hp.1 hp.2
  have hA:ContDiffAt ℝ ∞ (fun p:ℝ×ℝ=>1-p.1*p.2^2) p:=by fun_prop
  have hB:=hA.rpow_const_of_ne (p:=((n:ℝ)-1)/2) hp₀.ne'
  have hC:ContDiffAt ℝ ∞ (fun p:ℝ×ℝ=>2*p.2^n) p:=by fun_prop
  exact (hC.mul hB).contDiffWithinAt

theorem rootTorsionI_smooth (n:ℕ):ContDiffOn ℝ ∞ (rootTorsionI n) (Iio 1):=
  (rootTorsionIntegrand_smooth n).parametric_integral isOpen_Iio isCompact_Icc Subset.rfl (isCompact_Icc.measure_lt_top.ne)

theorem rootTorsionD_smooth (n:ℕ):ContDiffOn ℝ ∞ (rootTorsionD n) (Iio 1):=by
  intro t ht
  have hA:ContDiffAt ℝ ∞ (fun t:ℝ=>1-t) t:=by fun_prop
  have hB:=hA.rpow_const_of_ne (p:=-((n:ℝ)+1)/2) (sub_pos.mpr ht).ne'
  exact hB.contDiffWithinAt.mul (rootTorsionI_smooth n t ht)

theorem rootTorsionPrimitive_derivative (n:ℕ){t:ℝ}(ht:t<1):HasDerivAt (rootTorsionPrimitive n) (rootTorsionD n t) t:=by
  have hC:ContinuousOn (rootTorsionD n) (uIcc 0 t):=(rootTorsionD_smooth n).continuousOn.mono (by
    intro z hz; exact hz.2.trans_lt (max_lt (by norm_num) ht))
  have hAt:ContinuousAt (rootTorsionD n) t:=(rootTorsionD_smooth n).continuousOn.continuousAt (Iio_mem_nhds ht)
  exact intervalIntegral.integral_hasDerivAt_right hC.intervalIntegrable ((rootTorsionD_smooth n).continuousOn.stronglyMeasurableAtFilter (μ:=volume) isOpen_Iio t ht) hAt

theorem rootTorsionPrimitive_smooth (n:ℕ):ContDiffOn ℝ ∞ (rootTorsionPrimitive n) (Iio 1):=by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Iio]
  refine ⟨fun t ht=>(rootTorsionPrimitive_derivative n ht).differentiableAt.differentiableWithinAt,?_⟩
  apply (rootTorsionD_smooth n).congr
  intro t ht
  exact (rootTorsionPrimitive_derivative n ht).deriv

end YauGap.Limit
