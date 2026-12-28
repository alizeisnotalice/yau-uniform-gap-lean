module
public import YauGap.Rotation.AngularScaleGeometryTraceUnit

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
namespace YauGap.Rotation
open Geometry Hodge Harmonic Sampling

/-- One physical ball's localized scalar trace. Only physical growth
at points of U is used, and the volume terms stay on the actual
3h enlargement on the sphere. Uniform constants depend on n alone. -/
theorem angularScale_trace_local (n:ℕ):
    ∃ C:ℝ,0<C∧∀ {U:Set (LocalAmbient n)}(hU:MeasurableSet U)(hUS:U⊆unitSphere n)
      (x:LocalAmbient n),‖x‖=1→∀ (μ:Measure (LocalAmbient n))[IsFiniteMeasure μ]
    {h κ:ℝ},0<h→h≤1/8→0≤κ→
    (∀q∈U,∀s,0<s→s≤6*h→μ (ball q s)≤ENNReal.ofReal (κ*s^n))→
    ∀ {Z:LocalAmbient n→ℝ},ContDiff ℝ 1 Z→
    (∫⁻ q in U∩ball x h,ENNReal.ofReal (‖Z q‖^2)∂μ)≤
      ENNReal.ofReal (C*κ/h)*(∫⁻ q in closedBall x (3*h),ENNReal.ofReal (‖Z q‖^2)∂sphereVolume n)+
      ENNReal.ofReal (C*κ*h)*(∫⁻ q in closedBall x (3*h),ENNReal.ofReal (‖sphereVolumeGradient Z q‖^2)∂sphereVolume n):=by
  obtain ⟨L,hL,hCut⟩:=angularScale_trace_chart_cutoff n
  let v:ℝ:=(volume (closedBall (0:EuclideanSpace ℝ (Fin (n+1))) 1)).toReal
  have hv:0<v:=projector_unitBall_volume_pos _
  let C:=((2+16*L^2)+64)*(6:ℝ)^n/v
  have hC:0<C:=by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro U hU hUS x hx μ _ h κ hh hhSmall hκ hGrowth Z hZ
  let T:=(ℝ∙x)ᗮ
  let D:=sphereVolumeChart x
  let A:Set T:=ball 0 h∩D ⁻¹' U
  let K:Set T:=closedBall 0 (2*h)
  have hA:MeasurableSet A:=measurableSet_ball.inter (hU.preimage (measurableEmbedding_sphereVolumeChart x).measurable)
  have hAK:A⊆K:=fun u hu=>mem_closedBall.mpr (by
    have hd:=mem_ball.mp hu.1
    linarith)
  have hKsmall:K⊆ball 0 (1/2):=fun u hu=>mem_ball.mpr (by
    have hd:=mem_closedBall.mp hu
    linarith)
  have hAcover:U∩ball x h⊆D '' A:=by
    intro q hq
    have hqs:q∈sphere (0:LocalAmbient n) 1:=by rw [←unitSphere_eq_sphere];exact hUS hq.1
    obtain ⟨u,hu,he⟩:=(sphereVolumeChart_ball_sandwich x hx hh (by linarith)).2 ⟨hqs,hq.2⟩
    exact ⟨u,⟨hu,by change sphereVolumeChart x u∈U;rw [he];exact hq.1⟩,he⟩
  have hGrowth' :∀q∈D '' A,∀l:ℝ,0<l→l≤6*h→μ (ball q l)≤ENNReal.ofReal (κ*l^n):=by
    rintro q ⟨u,hu,rfl⟩
    exact hGrowth _ hu.2
  obtain ⟨ψ,hψ,hψOn,hψOff,hψ1,hψDer⟩:=hCut x h hh
  have hd:Module.finrank ℝ (LocalAmbient n)=n+2:=by simp
  have hTrace:=projector_sphere_trace_cutoff n hd x hx μ hh hκ hA hAK isClosed_closedBall hKsmall
    hGrowth' hψ (fun u hu=>hψOn u hu.1) hψOff hψ1 hL hψDer hZ
  dsimp only at hTrace
  rw [angularScale_trace_unitVolume x hx] at hTrace
  have hB:D '' K⊆unitSphere n∩closedBall x (3*h):=angularScale_trace_chart_enlarged hx hh hhSmall
  have hVol(f:LocalAmbient n→ℝ≥0∞):
      (∫⁻ q in D '' K,f q∂(μHE[n+1]:Measure (LocalAmbient n)))≤
        ∫⁻ q in closedBall x (3*h),f q∂sphereVolume n:=by
    apply lintegral_mono'
    · exact le_trans (Measure.restrict_mono hB le_rfl) (by
        change _≤((μHE[n+1]:Measure (LocalAmbient n)).restrict (unitSphere n)).restrict (closedBall x (3*h))
        rw [Measure.restrict_restrict measurableSet_closedBall,inter_comm])
    · exact le_rfl
  have hC0:(2+16*L^2)*(6:ℝ)^n/v≤C:=by
    dsimp [C]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hv.le
  have hC1:64*(6:ℝ)^n/v≤C:=by
    dsimp [C]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg L]) (by positivity)) hv.le
  refine (lintegral_mono' (Measure.restrict_mono hAcover le_rfl) le_rfl).trans (hTrace.trans ?_)
  apply add_le_add
  · apply mul_le_mul'
    · apply ENNReal.ofReal_le_ofReal
      have he:(2+16*L^2)*(κ*(6:ℝ)^n)/(v*h)=((2+16*L^2)*(6:ℝ)^n/v)*κ/h:=by ring
      rw [he]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC0 hκ) hh.le
    · exact hVol _
  · apply mul_le_mul'
    · apply ENNReal.ofReal_le_ofReal
      have he:64*(κ*(6:ℝ)^n)*h/v=(64*(6:ℝ)^n/v)*κ*h:=by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 hκ) hh.le
    · exact hVol _

end YauGap.Rotation
