module
public import YauGap.Limit.RootPoissonTorsionScalar

@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff Interval
namespace YauGap.Limit

def rootTorsionIntegrandDeriv (n:ℕ)(t s:ℝ):ℝ:=
  (2*s^n)*((((n:ℝ)-1)/2)*(1-t*s^2)^(((n:ℝ)-1)/2-1)*(-s^2))

theorem rootTorsionIntegrandDeriv_actual (n:ℕ){t s:ℝ}(ht:t<1)(hs:s∈Icc (0:ℝ) 1):
    HasDerivAt (fun z=>rootTorsionIntegrand n z s) (rootTorsionIntegrandDeriv n t s) t:=by
  have hbase:HasDerivAt (fun z:ℝ=>1-z*s^2) (-s^2) t:=by
    convert (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).mul_const (s^2)) using 1 <;> try ring
    funext z; simp only [Pi.sub_apply,id_eq]; ring
  have hd:=hbase.rpow_const (p:=((n:ℝ)-1)/2) (Or.inl (rootTorsionBase_pos ht hs).ne')
  convert hd.const_mul (2*s^n) using 1 <;> first | rfl | (unfold rootTorsionIntegrandDeriv; ring)

theorem rootTorsionIntegrandDeriv_cont (n:ℕ):ContinuousOn (Function.uncurry (rootTorsionIntegrandDeriv n)) (Iio (1:ℝ)×ˢ Icc (0:ℝ) 1):=by
  intro p hp
  have hp₀:0<1-p.1*p.2^2:=rootTorsionBase_pos hp.1 hp.2
  have hA:ContDiffAt ℝ ∞ (fun p:ℝ×ℝ=>1-p.1*p.2^2) p:=by fun_prop
  have hB:=hA.rpow_const_of_ne (p:=((n:ℝ)-1)/2-1) hp₀.ne'
  have hC:ContinuousAt (fun p:ℝ×ℝ=>2*p.2^n) p:=by fun_prop
  have hD:ContinuousAt (fun p:ℝ×ℝ=>-p.2^2) p:=by fun_prop
  exact (hC.mul ((hB.continuousAt.const_mul _).mul hD)).continuousWithinAt

theorem rootTorsionI_derivative (n:ℕ){t:ℝ}(ht:t<1):
    HasDerivAt (rootTorsionI n) (∫ s in Icc (0:ℝ) 1,rootTorsionIntegrandDeriv n t s) t:=by
  let S:=Icc (0:ℝ) 1
  let μ:=volume.restrict S
  let T:=Icc (t-1) ((t+1)/2)
  have hT:T∈𝓝 t:=Icc_mem_nhds (by linarith) (by linarith)
  have hT1:T⊆Iio 1:=fun x hx=>hx.2.trans_lt (by linarith)
  have hFt (z:ℝ)(hz:z<1):ContinuousOn (rootTorsionIntegrand n z) S:=
    (rootTorsionIntegrand_smooth n).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs=>⟨hz,hs⟩)
  have hDt (z:ℝ)(hz:z<1):ContinuousOn (rootTorsionIntegrandDeriv n z) S:=
    (rootTorsionIntegrandDeriv_cont n).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs=>⟨hz,hs⟩)
  have hDcomp:ContinuousOn (fun p:ℝ×ℝ=>‖rootTorsionIntegrandDeriv n p.1 p.2‖) (T×ˢ S):=
    (rootTorsionIntegrandDeriv_cont n).norm.mono (prod_mono hT1 subset_rfl)
  obtain ⟨B,hB⟩:=(isCompact_Icc.prod isCompact_Icc).bddAbove_image hDcomp
  have hBbd(z:ℝ)(hz:z∈T)(s:ℝ)(hs:s∈S):‖rootTorsionIntegrandDeriv n z s‖≤B:=
    hB ⟨(z,s),⟨hz,hs⟩,rfl⟩
  have hI:Integrable (rootTorsionIntegrand n t) μ:=(hFt t ht).integrableOn_compact isCompact_Icc
  have hMeas:∀ᶠz in 𝓝 t,AEStronglyMeasurable (rootTorsionIntegrand n z) μ:=by
    filter_upwards[Iio_mem_nhds ht] with z hz
    exact (hFt z hz).aestronglyMeasurable isClosed_Icc.measurableSet
  have hDM:AEStronglyMeasurable (rootTorsionIntegrandDeriv n t) μ:=(hDt t ht).aestronglyMeasurable isClosed_Icc.measurableSet
  have hSM:∀ᵐ s∂μ,s∈S:=ae_restrict_mem isClosed_Icc.measurableSet
  have hDer:∀ᵐ s∂μ,∀z∈T,HasDerivAt (fun z=>rootTorsionIntegrand n z s) (rootTorsionIntegrandDeriv n z s) z:=
    hSM.mono fun s hs z hz=>rootTorsionIntegrandDeriv_actual n (hT1 hz) hs
  have hBound:∀ᵐ s∂μ,∀z∈T,‖rootTorsionIntegrandDeriv n z s‖≤(fun _=>B) s:=hSM.mono fun s hs z hz=>hBbd z hz s hs
  have hBI:Integrable (fun _=>B) μ:=integrable_const B
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hT hMeas hI hDM hBound hBI hDer).2

end YauGap.Limit
