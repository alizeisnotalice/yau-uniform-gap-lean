module
public import YauGap.Rotation.IncrementComponentTraceNormalized
public import YauGap.Rotation.IncrementActualComponentGrouping

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
set_option maxHeartbeats 1700000

theorem increment_integral_restrict_of_ae_support {X:Type*}[MeasurableSpace X]{μ:Measure X}
    {P:Set X}(hP:MeasurableSet P){f:X→ℝ}(hf:∀ᵐ x∂μ,x∉P→f x=0):
    (∫x,f x∂μ)=∫x in P,f x∂μ:=by
  rw [←integral_indicator hP]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  by_cases h:x∈P
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h,hx h]

/-- Local surface test bound with the genuinely separate leading and
projector-error sources. The error is retained as its actual signed
pairing for variable-projector removal, not replaced by a norm. -/
theorem increment_surface_local_receiver (n:ℕ):
    ∃ K:ℝ,0<K∧∀ {M:Set (LocalAmbient n)}(hM:Hypersurface M)
      {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
      {P:Set (LocalAmbient n)}(hP:MeasurableSet P)(hPM:P⊆M)
      {t κ C:ℝ},0<t→t≤1/8→0≤κ→0≤C→
      (∀q∈P,∀s,0<s→s≤6*t→surfaceMeasure M (ball q s)≤ENNReal.ofReal (κ*s^n))→
      ∀ (b:SmoothSphereTests n)(c₀:ℝ),IncrementComponentTest t C b c₀→
      ∀ e v:LocalAmbient n,‖e‖≤1→‖v‖≤1→
      ∀ (D Lead Err:RoundSphere n→LocalAmbient n),
      let m:=sphericalSurfaceMeasure M
      let mP:=m.restrict (Subtype.val ⁻¹' P)
      MemLp Lead 2 m→MemLp Err 2 m→
      (D=ᵐ[m]fun x=>Lead x+Err x)→
      (∀ᵐ x:RoundSphere n∂m,(x:LocalAmbient n)∉P→Lead x=0)→
      let φ:=incrementScalarDivTest b.val v
      let Q:=incrementSurfaceWedgeTest M c e (fun _=>v) (gradient b.val)
      |∫x:RoundSphere n,⟪D x,Q x⟫_ℝ∂m|+
        |∫x:RoundSphere n,φ x*⟪D x,e⟫_ℝ∂m|≤
      K*Real.sqrt ((1+C)*κ*t)*Real.sqrt (∫x:RoundSphere n,‖Lead x‖^2∂mP)+
        |∫x:RoundSphere n,⟪Err x,Q x⟫_ℝ∂m|+
        |∫x:RoundSphere n,φ x*⟪Err x,e⟫_ℝ∂m|:=by
  obtain ⟨A,hA,hTr⟩:=increment_component_trace_normalized n
  let K:=3*Real.sqrt A
  have hK:0<K:=by dsimp[K];positivity
  refine ⟨K,hK,?_⟩
  intro M hM c hc P hP hPM t κ C ht hts hκ hC hGrowth b c0 hb e v he hv D Lead Err
  dsimp only
  let m:=sphericalSurfaceMeasure M
  let P':Set (RoundSphere n):=Subtype.val ⁻¹' P
  let mP:=m.restrict P'
  letI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
  letI:IsFiniteMeasure mP:=by unfold mP;infer_instance
  intro hL hErr hDE hSupp
  let φ:=incrementScalarDivTest b.val v
  let Q:=incrementSurfaceWedgeTest M c e (fun _=>v) (gradient b.val)
  have hP':MeasurableSet P':=hP.preimage measurable_subtypeVal
  have hQ:MemLp (fun x:RoundSphere n=>Q x) 2 m:=increment_surface_wedge_memLp hM hc e v b.property
  have hφ:MemLp (fun x:RoundSphere n=>φ x) 2 m:=actual_normalized_test_memLp
    ((increment_scalarDivTest_smooth b.property v).continuous.comp continuous_subtypeVal)
  have hLQ:Integrable (fun x:RoundSphere n=>⟪Lead x,Q x⟫_ℝ) m:=increment_memLp_inner_integrable hL hQ
  have hEQ:Integrable (fun x:RoundSphere n=>⟪Err x,Q x⟫_ℝ) m:=increment_memLp_inner_integrable hErr hQ
  have hLφ:Integrable (fun x:RoundSphere n=>φ x*⟪Lead x,e⟫_ℝ) m:=by
    have hh:MemLp (fun x:RoundSphere n=>⟪Lead x,e⟫_ℝ) 2 m:=(hL.continuousLinearMap_comp (innerSL ℝ e)).ae_eq
      (ae_of_all _ fun x=>by rw [innerSL_apply_apply];exact real_inner_comm _ _)
    exact hφ.integrable_mul hh
  have hEφ:Integrable (fun x:RoundSphere n=>φ x*⟪Err x,e⟫_ℝ) m:=by
    have hh:MemLp (fun x:RoundSphere n=>⟪Err x,e⟫_ℝ) 2 m:=(hErr.continuousLinearMap_comp (innerSL ℝ e)).ae_eq
      (ae_of_all _ fun x=>by rw [innerSL_apply_apply];exact real_inner_comm _ _)
    exact hφ.integrable_mul hh
  have hD1:(∫x:RoundSphere n,⟪D x,Q x⟫_ℝ∂m)=
      (∫x:RoundSphere n,⟪Lead x,Q x⟫_ℝ∂mP)+(∫x:RoundSphere n,⟪Err x,Q x⟫_ℝ∂m):=by
    have hR: (∫x:RoundSphere n,⟪Lead x,Q x⟫_ℝ∂m)=∫x:RoundSphere n,⟪Lead x,Q x⟫_ℝ∂mP:=
      increment_integral_restrict_of_ae_support hP' (hSupp.mono fun x hx hn=>by rw [hx hn,inner_zero_left])
    rw [←hR,←integral_add hLQ hEQ]
    apply integral_congr_ae
    filter_upwards [hDE] with x hx
    rw [hx,inner_add_left]
  have hD2:(∫x:RoundSphere n,φ x*⟪D x,e⟫_ℝ∂m)=
      (∫x:RoundSphere n,φ x*⟪Lead x,e⟫_ℝ∂mP)+(∫x:RoundSphere n,φ x*⟪Err x,e⟫_ℝ∂m):=by
    have hR:(∫x:RoundSphere n,φ x*⟪Lead x,e⟫_ℝ∂m)=∫x:RoundSphere n,φ x*⟪Lead x,e⟫_ℝ∂mP:=
      increment_integral_restrict_of_ae_support hP' (hSupp.mono fun x hx hn=>by rw [hx hn,inner_zero_left,mul_zero])
    rw [←hR,←integral_add hLφ hEφ]
    apply integral_congr_ae
    filter_upwards [hDE] with x hx
    rw [hx,inner_add_left,mul_add]
  have hSupport:∀ᵐ x:RoundSphere n∂mP,(x:LocalAmbient n)∈M:=
    ae_mono Measure.restrict_le_self (sphericalSurfaceMeasure_ae hM)
  obtain ⟨h1,h2⟩:=increment_surface_firstOrder_pairs hM hc mP hSupport Lead
    (hL.mono_measure Measure.restrict_le_self) e v he hv b.property
  obtain ⟨_,_,hY,hF⟩:=hTr hM hP hPM ht hts hκ hC hGrowth b c0 hb v hv
  let B:=Real.sqrt (∫x:RoundSphere n,‖Lead x‖^2∂mP)
  let R:=Real.sqrt ((1+C)*κ*t)
  have hS:Real.sqrt (A*(1+C)*κ*t)=Real.sqrt A*R:=by
    rw [show A*(1+C)*κ*t=A*((1+C)*κ*t) by ring,Real.sqrt_mul hA.le]
  have h1':|∫x:RoundSphere n,⟪Lead x,Q x⟫_ℝ∂mP|≤2*B*(Real.sqrt A*R):=
    h1.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hY).trans_eq hS) (by positivity))
  have h2':|∫x:RoundSphere n,φ x*⟪Lead x,e⟫_ℝ∂mP|≤B*(Real.sqrt A*R):=
    h2.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hF).trans_eq hS) (Real.sqrt_nonneg _))
  rw [hD1,hD2]
  let E₁:=∫x:RoundSphere n,⟪Err x,Q x⟫_ℝ∂m
  let E₂:=∫x:RoundSphere n,φ x*⟪Err x,e⟫_ℝ∂m
  have h: |(∫x:RoundSphere n,⟪Lead x,Q x⟫_ℝ∂mP)+E₁|+
      |(∫x:RoundSphere n,φ x*⟪Lead x,e⟫_ℝ∂mP)+E₂|≤
      2*B*(Real.sqrt A*R)+|E₁|+(B*(Real.sqrt A*R)+|E₂|):=
    add_le_add ((abs_add_le _ _).trans (add_le_add h1' le_rfl))
      ((abs_add_le _ _).trans (add_le_add h2' le_rfl))
  refine h.trans_eq ?_
  change 2*B*(Real.sqrt A*R)+|E₁|+(B*(Real.sqrt A*R)+|E₂|)=K*R*B+|E₁|+|E₂|
  dsimp only [K]
  ring

end YauGap.Rotation
