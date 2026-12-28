module
public import YauGap.Rotation.ProjectedGradientRegularVolumeSchur
public import YauGap.Sampling.LocalRieszPower

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation
open Sampling

variable {X:Type*}[PseudoMetricSpace X][SecondCountableTopology X][MeasurableSpace X][BorelSpace X]

theorem projectedRegular_kernel_eq (d:ℕ) {r:ℝ} (x y:X) :
    localInversePower (d:ℝ) (r/2) x y=rootWedgeMetricTruncated d r x y := by
  unfold localInversePower rootWedgeMetricTruncated
  rw [dist_comm x y]
  by_cases h:0<dist y x∧dist y x<r
  · rw [if_pos h,indicator_of_mem (show (x,y)∈{p:X×X|0<dist p.2 p.1∧dist p.2 p.1<2*(r/2)} by
        change 0<dist y x∧dist y x<2*(r/2)
        constructor;exact h.1;linarith [h.2])]
    rw [Real.rpow_neg h.1.le,Real.rpow_natCast,one_div]
  · rw [if_neg h,indicator_of_notMem (fun H=>h (by
        change 0<dist y x∧dist y x<2*(r/2) at H
        exact ⟨H.1,by linarith [H.2]⟩))]

theorem projectedRegular_truncated_measurable (d:ℕ) (r:ℝ) :
    Measurable (Function.uncurry (rootWedgeMetricTruncated (X:=X) d r)) := by
  have he : rootWedgeMetricTruncated (X:=X) d r=localInversePower (d:ℝ) (r/2):=by
    funext x y;exact (projectedRegular_kernel_eq d x y).symm
  rw [he]
  exact measurable_localInversePower _ _

def projectedRegular_ballRaw (τ ν:Measure X) (h:ℝ) (F:X→X→ℝ≥0∞):ℝ≥0∞ :=
  ∫⁻ y,∫⁻ x in ball y h,F y x∂ν∂τ

theorem projectedRegular_ballRaw_add (τ ν:Measure X) [SFinite τ][SFinite ν]
    (h:ℝ) (F G:X→X→ℝ≥0∞) (hF:Measurable (Function.uncurry F)) (hG:Measurable (Function.uncurry G)):
    projectedRegular_ballRaw τ ν h (fun y x=>F y x+G y x)=
      projectedRegular_ballRaw τ ν h F+projectedRegular_ballRaw τ ν h G := by
  have hMeas (F:X→X→ℝ≥0∞) (hF:Measurable (Function.uncurry F)) :
      Measurable (fun y=>∫⁻ x in ball y h,F y x∂ν) := by
    let J:=fun p:X×X=>if dist p.2 p.1<h then F p.1 p.2 else 0
    have hJ:Measurable J:=hF.ite (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const) measurable_const
    have he(y:X):(∫⁻ x in ball y h,F y x∂ν)=∫⁻ x,J (y,x)∂ν:=by
      rw [←lintegral_indicator measurableSet_ball]
      apply lintegral_congr
      intro x
      by_cases hx:x∈ball y h <;> simp [J,indicator_apply,mem_ball] at * <;> simp [hx]
    simp_rw [he]
    exact hJ.lintegral_prod_right'
  unfold projectedRegular_ballRaw
  have he(y:X):(∫⁻ x in ball y h,F y x+G y x∂ν)=
      (∫⁻ x in ball y h,F y x∂ν)+(∫⁻ x in ball y h,G y x∂ν):=
    lintegral_add_left (hF.comp (measurable_const.prodMk measurable_id)) _
  simp_rw [he]
  exact lintegral_add_left (hMeas F hF) _

theorem projectedRegular_ballRaw_center (τ ν:Measure X) [SFinite τ][SFinite ν]
    (h:ℝ) (f:X→ℝ≥0∞) (B:ℝ≥0∞) (hf:Measurable f)
    (hB:∀y,ν (ball y h)≤B) :
    projectedRegular_ballRaw τ ν h (fun y _=>f y)≤B*(∫⁻ y,f y∂τ) := by
  unfold projectedRegular_ballRaw
  calc
    _=∫⁻ y,ν (ball y h)*f y∂τ:=by
      congr 1;funext y
      rw [lintegral_const,Measure.restrict_apply_univ,mul_comm]
    _≤∫⁻ y,B*f y∂τ:=lintegral_mono (fun y=>mul_le_mul_left (hB y) _)
    _=B*(∫⁻ y,f y∂τ):=lintegral_const_mul _ hf

theorem projectedRegular_bulk_center_budget (τ ν:Measure X) [SFinite τ][SFinite ν]
    (d:ℕ) {h r κ V:ℝ} (hh:0<h) (hr:0<r) (hhr:h≤r) (hκ:0≤κ) (hV:0≤V)
    (hVol:∀x s,0<s→s≤r→ν (ball x s)≤ENNReal.ofReal (V*s^(d+1)))
    (hArea:∀x s,0<s→s≤r→τ (ball x s)≤ENNReal.ofReal (κ*s^d))
    (f:X→ℝ≥0∞) (hf:Measurable f):
    projectedRegular_ballRaw τ ν h
      (fun y _=>(∫⁻ z,rootWedgeMetricTruncated d r y z*f z∂ν)^2)≤
      ENNReal.ofReal (V*h^(d+1))*(12*(ENNReal.ofReal (((2:ℝ)^d)^2*V*κ*r)*(∫⁻ z,f z^2∂ν))) := by
  have hMeas:Measurable (fun y=>(∫⁻ z,rootWedgeMetricTruncated d r y z*f z∂ν)^2):=
    (((projectedRegular_truncated_measurable (X:=X) d r).mul (hf.comp measurable_snd)).lintegral_prod_right').pow_const 2
  refine (projectedRegular_ballRaw_center τ ν h _ _ hMeas (fun y=>hVol y h hh hhr)).trans ?_
  exact mul_le_mul_right (root_wedge_truncated_reverse_schur ν τ d hr hV hκ hVol hArea f hf) _

theorem projectedRegular_bulk_volume_budget (τ ν:Measure X) [SFinite τ][SFinite ν]
    (d:ℕ) {h r κ V:ℝ} (hh:0<h) (hr:0<r) (hhr:h≤r) (hκ:0≤κ) (hV:0≤V)
    (hVol:∀x s,0<s→s≤r→ν (ball x s)≤ENNReal.ofReal (V*s^(d+1)))
    (hArea:∀x s,0<s→s≤r→τ (ball x s)≤ENNReal.ofReal (κ*s^d))
    (f:X→ℝ≥0∞) (hf:Measurable f):
    projectedRegular_ballRaw τ ν h
      (fun _ x=>(∫⁻ z,rootWedgeMetricTruncated d r x z*f z∂ν)^2)≤
      ENNReal.ofReal (κ*h^d)*(12*(ENNReal.ofReal (((2:ℝ)^d)^2*(V*r)*V*r)*(∫⁻ z,f z^2∂ν))) := by
  have hMeas:Measurable (fun x=>(∫⁻ z,rootWedgeMetricTruncated d r x z*f z∂ν)^2):=
    (((projectedRegular_truncated_measurable (X:=X) d r).mul (hf.comp measurable_snd)).lintegral_prod_right').pow_const 2
  have hOverlap:=projectedRegular_ball_overlap_lintegral τ ν _ hMeas h (ENNReal.ofReal (κ*h^d))
    (fun y=>hArea y h hh hhr)
  refine hOverlap.trans ?_
  have hVol' (x:X) (s:ℝ) (hs:0<s) (hsr:s≤r) : ν (ball x s)≤ENNReal.ofReal ((V*r)*s^d):=by
    refine (hVol x s hs hsr).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [pow_succ]
    have h := mul_le_mul_of_nonneg_left hsr (mul_nonneg hV (pow_nonneg hs.le d))
    nlinarith only [h]
  exact mul_le_mul_right (root_wedge_truncated_derivative_schur ν ν d hr (by positivity) hV hVol' hVol f hf) _

theorem projectedRegular_jump_center_budget (μ τ ν:Measure X) [SFinite μ][SFinite τ][SFinite ν]
    (d:ℕ) {h r κ V T:ℝ} (hh:0<h) (hr:0<r) (hhr:h≤r) (hκ:0≤κ) (hV:0≤V) (hT:0≤T)
    (hVol:∀x s,0<s→s≤r→ν (ball x s)≤ENNReal.ofReal (V*s^(d+1)))
    (hArea:∀x s,0<s→s≤r→μ (ball x s)≤ENNReal.ofReal (κ*s^d))
    (A:X→X→ℝ≥0∞) (hA:Measurable (Function.uncurry A))
    (hPair:∀s,0<s→s≤r→projectedRegular_pairMass μ τ A s≤ENNReal.ofReal (T*s^(d+1))) :
    projectedRegular_ballRaw τ ν h
      (fun y _=>(∫⁻ z,rootWedgeMetricTruncated d r y z*A y z∂μ)^2)≤
      ENNReal.ofReal (V*h^(d+1))*(12*ENNReal.ofReal (((2:ℝ)^d)^2*κ*T*r)) := by
  have hMeas:Measurable (fun y=>(∫⁻ z,rootWedgeMetricTruncated d r y z*A y z∂μ)^2):=
    (((projectedRegular_truncated_measurable (X:=X) d r).mul hA).lintegral_prod_right').pow_const 2
  refine (projectedRegular_ballRaw_center τ ν h _ _ hMeas (fun y=>hVol y h hh hhr)).trans ?_
  exact mul_le_mul_right (projectedRegular_angular_center_schur μ τ d hr hκ hT hArea A hA hPair) _

end YauGap.Rotation
