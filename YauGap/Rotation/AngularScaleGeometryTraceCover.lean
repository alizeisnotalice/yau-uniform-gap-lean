module
public import YauGap.Rotation.AngularScaleGeometryTraceLocal

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators Classical
namespace YauGap.Rotation
open Geometry Hodge Harmonic Sampling

variable {X J:Type*}[MeasurableSpace X]

/-- Finite measurable genuine cover, no disjointness of the original
cover required. -/
theorem angularScale_trace_cover_lintegral (μ:Measure X)(I:Finset J)(P:J→Set X)(U:Set X)
    (hU:MeasurableSet U)(hP:∀i∈I,MeasurableSet (P i))(hCov:U⊆⋃i∈I,P i)
    (f:X→ℝ≥0∞)(hf:Measurable f):
    (∫⁻ q in U,f q∂μ)≤∑i∈I,∫⁻ q in P i,f q∂μ:=by
  classical
  rw [←lintegral_indicator hU]
  have hEq:(∑i∈I,∫⁻ q in P i,f q∂μ)=∫⁻ q,∑i∈I,(P i).indicator f q∂μ:=by
    rw [lintegral_finsetSum _ (fun i hi=>hf.indicator (hP i hi))]
    exact Finset.sum_congr rfl (fun i hi=>(lintegral_indicator (μ:=μ) (hP i hi) f).symm)
  rw [hEq]
  apply lintegral_mono
  intro q
  change U.indicator f q≤∑ i∈I,(P i).indicator f q
  by_cases hq:q∈U
  · obtain ⟨i,hiI,hiP⟩:=mem_iUnion₂.mp (hCov hq)
    rw [indicator_of_mem hq,←indicator_of_mem hiP (f:=f)]
    exact Finset.single_le_sum (f:=fun j:J=>(P j).indicator f q) (fun _ _=>zero_le) hiI
  · rw [indicator_of_notMem hq];exact zero_le

/-- Bounded overlap for the actual enlarged sets, with all volume
terms kept inside the prescribed common neighborhood O. -/
theorem angularScale_trace_overlap_lintegral (μ:Measure X)(I:Finset J)(P:J→Set X)(O:Set X)
    (hO:MeasurableSet O)(hP:∀i∈I,MeasurableSet (P i))(hSub:∀i∈I,P i⊆O)
    (L:ℕ)(hCount:∀q,(I.filter (fun i=>q∈P i)).card≤L)
    (f:X→ℝ≥0∞)(hf:Measurable f):
    (∑i∈I,∫⁻ q in P i,f q∂μ)≤(L:ℝ≥0∞)*(∫⁻ q in O,f q∂μ):=by
  classical
  have hEq:(∑i∈I,∫⁻ q in P i,f q∂μ)=∫⁻ q,∑i∈I,(P i).indicator f q∂μ:=by
    rw [lintegral_finsetSum _ (fun i hi=>hf.indicator (hP i hi))]
    exact Finset.sum_congr rfl (fun i hi=>(lintegral_indicator (μ:=μ) (hP i hi) f).symm)
  rw [hEq,←lintegral_indicator hO,←lintegral_const_mul _ (hf.indicator hO)]
  apply lintegral_mono
  intro q
  change (∑ i∈I,(P i).indicator f q)≤(L:ℝ≥0∞)*O.indicator f q
  by_cases hq:q∈O
  · rw [indicator_of_mem hq]
    calc
      _=∑i∈I.filter (fun i=>q∈P i),f q:=by rw [Finset.sum_filter];rfl
      _=((I.filter (fun i=>q∈P i)).card:ℝ≥0∞)*f q:=by rw [Finset.sum_const,nsmul_eq_mul]
      _≤_:=mul_le_mul_left (by exact_mod_cast hCount q) _
  · rw [indicator_of_notMem hq,mul_zero]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro i hi
    exact indicator_of_notMem (fun hp=>hq (hSub i hi hp)) _

/-- Global localized trace-scale on any actual measurable U in the unit
sphere and any containing enlargement O. The finite equal-radius
cover and its Euclidean bounded overlap are the verified physical
ones. This proves the original h⁻¹ and h factors with the genuine
sphere volume and tangential scalar gradient. -/
theorem angularScale_trace_global_scalar (n:ℕ):
    ∃ C:ℝ,0<C∧∀ {U O:Set (LocalAmbient n)}(hU:MeasurableSet U)(hO:MeasurableSet O)(hUS:U⊆unitSphere n)
      (μ:Measure (LocalAmbient n))[IsFiniteMeasure μ]
    {h κ:ℝ},0<h→h≤1/8→0≤κ→(∀x∈U,closedBall x (3*h)⊆O)→
    (∀q∈U,∀s,0<s→s≤6*h→μ (ball q s)≤ENNReal.ofReal (κ*s^n))→
    ∀ {Z:LocalAmbient n→ℝ},ContDiff ℝ 1 Z→
    (∫⁻ q in U,ENNReal.ofReal (‖Z q‖^2)∂μ)≤
      ENNReal.ofReal (C*κ/h)*(∫⁻ q in O,ENNReal.ofReal (‖Z q‖^2)∂sphereVolume n)+
      ENNReal.ofReal (C*κ*h)*(∫⁻ q in O,ENNReal.ofReal (‖sphereVolumeGradient Z q‖^2)∂sphereVolume n):=by
  obtain ⟨C,hC,hLoc⟩:=angularScale_trace_local n
  let L:ℕ:=21^(n+2)
  refine ⟨C*L,by dsimp [L];positivity,?_⟩
  intro U O hU hO hUS μ _ h κ hh hhSmall hκ hSub hGrowth Z hZ
  obtain ⟨I,hI,_,hCov,hCount⟩:=projectorVariable_actual_equal_cover hUS hh
  let P (x:LocalAmbient n):=U∩ball x h
  let Q (x:LocalAmbient n):=closedBall x (3*h)
  have hPm(x:LocalAmbient n):MeasurableSet (P x):=hU.inter measurableSet_ball
  have hQm(x:LocalAmbient n):MeasurableSet (Q x):=measurableSet_closedBall
  have hPcov:U⊆⋃x∈I,P x:=by
    intro q hq
    obtain ⟨x,hx,hxq⟩:=mem_iUnion₂.mp (hCov hq)
    exact mem_iUnion₂.mpr ⟨x,hx,⟨hq,hxq⟩⟩
  let f (q:LocalAmbient n):=ENNReal.ofReal (‖Z q‖^2)
  let g (q:LocalAmbient n):=ENNReal.ofReal (‖sphereVolumeGradient Z q‖^2)
  have hf:Measurable f:=hZ.continuous.norm.pow 2 |>.measurable.ennreal_ofReal
  have hg:Measurable g:=(continuous_sphereVolumeGradient Z hZ).norm.pow 2 |>.measurable.ennreal_ofReal
  have hOverlap(q:LocalAmbient n):(I.filter (fun x=>q∈Q x)).card≤L:=by
    exact_mod_cast hCount q
  have hL(x:LocalAmbient n)(hx:x∈I):
      (∫⁻ q in P x,f q∂μ)≤ENNReal.ofReal (C*κ/h)*(∫⁻ q in Q x,f q∂sphereVolume n)+
      ENNReal.ofReal (C*κ*h)*(∫⁻ q in Q x,g q∂sphereVolume n):=
    hLoc hU hUS x (hUS (hI hx)) μ hh hhSmall hκ hGrowth hZ
  have Hf:=angularScale_trace_overlap_lintegral (sphereVolume n) I Q O hO (fun x _=>hQm x)
    (fun x hx=>hSub x (hI hx)) L hOverlap f hf
  have Hg:=angularScale_trace_overlap_lintegral (sphereVolume n) I Q O hO (fun x _=>hQm x)
    (fun x hx=>hSub x (hI hx)) L hOverlap g hg
  refine (angularScale_trace_cover_lintegral μ I P U hU (fun x _=>hPm x) hPcov f hf).trans
    ((Finset.sum_le_sum hL).trans ?_)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  refine (add_le_add (mul_le_mul_right Hf _) (mul_le_mul_right Hg _)).trans_eq ?_
  rw [←mul_assoc,←mul_assoc,←ENNReal.ofReal_natCast L,←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul (by positivity)]
  congr 2 <;> ring

end YauGap.Rotation
