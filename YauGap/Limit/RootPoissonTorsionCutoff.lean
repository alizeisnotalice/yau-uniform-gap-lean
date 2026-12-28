module
public import YauGap.Limit.RootPoissonTorsionEquation
public import YauGap.Hodge.Zonal
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public noncomputable section
open Filter Set Function
open scoped Topology ContDiff InnerProductSpace
open YauGap.Geometry YauGap.Hodge
namespace YauGap.Limit

def rootTorsionCutoff (n:ℕ)(a t:ℝ):ℝ :=
  if t<1 then (1-Real.smoothTransition ((t-a)/((1-a)/2)))*rootTorsionPrimitive n t else 0

theorem rootTorsionCutoff_eq (n:ℕ){a t:ℝ}(ha:a<1)(ht:t<a):
    rootTorsionCutoff n a t=rootTorsionPrimitive n t:=by
  rw [rootTorsionCutoff,if_pos (ht.trans ha),Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.le) (by linarith)),sub_zero,one_mul]

theorem rootTorsionCutoff_zero (n:ℕ){a t:ℝ}(ha:a<1)(ht:(1+a)/2≤t):
    rootTorsionCutoff n a t=0:=by
  unfold rootTorsionCutoff
  split_ifs
  · rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith : 0<(1-a)/2)).2 (by linarith)),sub_self,zero_mul]
  · rfl

theorem rootTorsionCutoff_smooth (n:ℕ){a:ℝ}(ha:a<1):ContDiff ℝ ∞ (rootTorsionCutoff n a):=by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht:t<1
  · have hA:ContDiff ℝ ∞ (fun z:ℝ=>1-Real.smoothTransition ((z-a)/((1-a)/2))) :=
      contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
    have hB:ContDiffAt ℝ ∞ (rootTorsionPrimitive n) t :=
      (rootTorsionPrimitive_smooth n t ht).contDiffAt (Iio_mem_nhds ht)
    apply (hA.contDiffAt.mul hB).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht] with z hz
    simp only [mem_Iio] at hz
    rw [rootTorsionCutoff,if_pos hz]
  · apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    have ht':(1+a)/2<t:=by linarith
    filter_upwards [Ioi_mem_nhds ht'] with z hz
    exact rootTorsionCutoff_zero n ha hz.le

theorem rootTorsionCutoff_deriv (n:ℕ){a t:ℝ}(ha:a<1)(ht:t<a):
    deriv (rootTorsionCutoff n a) t=rootTorsionD n t:=by
  have h : rootTorsionCutoff n a =ᶠ[𝓝 t] rootTorsionPrimitive n := by
    filter_upwards [Iio_mem_nhds ht] with z hz
    exact rootTorsionCutoff_eq n ha hz
  rw [h.deriv_eq,(rootTorsionPrimitive_derivative n (ht.trans ha)).deriv]

theorem rootTorsionCutoff_second (n:ℕ){a t:ℝ}(ha:a<1)(ht:t<a):
    deriv (deriv (rootTorsionCutoff n a)) t=deriv (rootTorsionD n) t:=by
  have h : deriv (rootTorsionCutoff n a) =ᶠ[𝓝 t] rootTorsionD n := by
    filter_upwards [Iio_mem_nhds ht] with z hz
    exact rootTorsionCutoff_deriv n ha hz
  exact h.deriv_eq

end YauGap.Limit
