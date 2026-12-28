module
public import YauGap.Limit.ActualMajorantTail
public import YauGap.Frequency.PhysicalFilteredEnergy

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Normalization Hodge Intrinsic
  YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:Set (E (n+2))}

/-- The first trace need not be centered; an actual zero-mean charge
annihilates the constant mode. -/
theorem physical_cross_bound_zero_mean_right (hM:Hypersurface M)(hn:0<n)
    {κ:ℝ}(hκ:0<κ)(u v:SmoothPhysicalTrace n)(hv:v.vec hM∈centered hM):
    |κ*thresholdForm M u.value v.value|≤
      (centeredIntrinsicDefect M (ENNReal.ofReal κ•surfaceMeasure M) ((n:ℝ)/2) u.value+
       centeredIntrinsicDefect M (ENNReal.ofReal κ•surfaceMeasure M) ((n:ℝ)/2) v.value)/2:=by
  have hr:=actual_centeredPhysicalTest_repr hM u
  dsimp only at hr
  have hvMean:=repr_mean hM (centeredPhysicalTest_repr_of_centered hM v hv)
  have hB:=B_eq hM hr (centeredPhysicalTest_repr_of_centered hM v hv)
  rw[thresholdForm_sub_const_left_of_mean_zero hM u.smooth.continuous v.smooth.continuous hvMean] at hB
  rw[←hB,abs_mul,abs_of_pos hκ,←centeredPhysicalTest_scaled_defect hM hκ,
    ←centeredPhysicalTest_scaled_defect hM hκ]
  exact (mul_le_mul_of_nonneg_left (B_cross_abs_le_sum hM hn
    (centeredPhysicalTest hM u) (centeredPhysicalTest hM v)) hκ.le).trans_eq (by ring)

/-- A full positive resolvent with arbitrary smooth input has its scaled
regular Hessian controlled by the centered quadratic defect, without
requiring a bound for the complete L² mass of the input. -/
theorem actual_resolvent_centered_hessian (hM:Hypersurface M)(hn:0<n)
    {c:Round n→Bool}(hc:GlobalSides (wall M) c)
    {κ σ:ℝ}(hκ:0<κ)(hσ:0<σ)(U:SmoothPhysicalTrace n)
    (A:ActualChamberExtension hM hc (U.resolvent hM hn (div_pos hσ hκ)).value
      (U.resolvent hM hn (div_pos hσ hκ)).smooth):
    σ*(∫q,glueSphereRegions M c (sphereHessianSquared∘radialExtension∘A.chambers) q
      ∂sphereVolume n)≤2*centeredIntrinsicDefect M (ENNReal.ofReal κ•surfaceMeasure M) ((n:ℝ)/2) U.value:=by
  let ht:=div_pos hσ hκ
  let V:=U.resolvent hM hn ht
  let W:=U.residual hM hn ht
  have hV:V.vec hM=fullP hM (σ/κ) (U.vec hM):=SmoothPhysicalTrace.vec_resolvent hM hn ht U
  have hW:W.vec hM=fullR hM (σ/κ) (U.vec hM):=SmoothPhysicalTrace.vec_residual hM hn ht U
  have hWc:W.vec hM∈centered hM:=by rw[hW];exact fullR_centered_mem hM _ _
  have hPair:=Frequency.adjacent_smooth_normal_pair hM hκ hσ (U.vec hM) V.smooth W.smooth hV hW
  let b:=fun q=>(κ/σ)*W.value q
  have hb:ContDiff ℝ ∞ b:=contDiff_const.mul W.smooth
  have hB:surfaceL2 hM b hb.continuous=(κ/σ)•W.vec hM:=surfaceL2_mul hM W.smooth.continuous _
  have hCh:=eqOn_sphereTraceCharge_of_normalPair hM hc V.smooth hb A.smooth A.rep (hB.symm ▸ hPair)
  obtain ⟨B,hb',hCh',_,_,_,hReilly,hPos⟩:=
    normalPair_reilly_of_ae_valueSlot hM hc V.smooth A.smooth A.rep
  have he:surfaceL2 hM B hb'.continuous=surfaceL2 hM b hb.continuous:=by
    apply surfaceL2_congr hM hb'.continuous hb.continuous
    filter_upwards[ae_restrict_mem (μ:=μHE[n]) hM.1.measurableSet] with q hq
    exact (hCh' hq).trans (hCh hq).symm
  rw[thresholdForm_congr_right_surfaceL2 hM V.smooth hb' hb he,
    thresholdForm_mul_right hM (V.smooth.of_le (by simp)) (W.smooth.of_le (by simp))] at hReilly
  have hScale:σ*(2*(κ/σ*thresholdForm M V.value W.value))=2*(κ*thresholdForm M V.value W.value):=by
    field_simp[hσ.ne'] <;> ring
  rw[hReilly,hScale]
  have hCross:=physical_cross_bound_zero_mean_right hM hn hκ V W hWc
  have hBnd:=centeredPhysicalTest_step_contract hM hn ht U
  have h1:=mul_le_mul_of_nonneg_left hBnd.1 hκ.le
  have h2:=mul_le_mul_of_nonneg_left hBnd.2 hκ.le
  rw[centeredPhysicalTest_scaled_defect hM hκ,centeredPhysicalTest_scaled_defect hM hκ] at h1 h2
  linarith[le_abs_self (κ*thresholdForm M V.value W.value)]

end YauGap.Limit
