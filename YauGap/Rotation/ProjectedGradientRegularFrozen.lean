module
public import YauGap.Rotation.ProjectedGradientRegularPair
public import YauGap.Spectral.NormalChainHessianAction
public import YauGap.Hodge.TraceGradient
public import YauGap.Sampling.LocalRadialStationarity

@[expose] public noncomputable section
open scoped ENNReal Topology ContDiff InnerProductSpace Classical
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation
open Geometry Harmonic Hodge Separation Sampling Spectral Limit

variable {n : ℕ} {M : Set (E (n+2))} {c : Round n→Bool}

def projectedRegular_frozenScalar (V:E (n+2)→E (n+2)) (b:E (n+2)) (q:E (n+2)) : ℝ :=
  ⟪b,traceRadialExtension V q⟫_ℝ

theorem projectedRegular_frozen_smooth {V:E (n+2)→E (n+2)} (hV:ContDiff ℝ ∞ V) (b:E (n+2)) :
    ContDiff ℝ ∞ (projectedRegular_frozenScalar V b) :=
  contDiff_const.inner ℝ (contDiff_traceRadialExtension hV)

theorem projectedRegular_frozen_eq (V:E (n+2)→E (n+2)) (b:E (n+2))
    {q:E (n+2)} (hq:‖q‖=1) :
    projectedRegular_frozenScalar V b q=⟪b,radialTangentField V q⟫_ℝ :=
  congrArg (fun z=>⟪b,z⟫_ℝ) (traceRadialExtension_eventuallyEq V hq).self_of_nhds

theorem projectedRegular_frozen_fderiv {V:E (n+2)→E (n+2)}
    (hV:ContDiff ℝ ∞ V) (b:E (n+2)) {q:E (n+2)} (hq:‖q‖=1) (w:E (n+2)) :
    fderiv ℝ (projectedRegular_frozenScalar V b) q w=
      ⟪b,fderiv ℝ (radialTangentField V) q w⟫_ℝ := by
  have he : projectedRegular_frozenScalar V b =ᶠ[𝓝 q]
      (fun x=>⟪b,radialTangentField V x⟫_ℝ) :=
    (traceRadialExtension_eventuallyEq V hq).mono (fun x hx=>congrArg (fun z=>⟪b,z⟫_ℝ) hx)
  rw [he.fderiv_eq (𝕜:=ℝ)]
  have hq₀:q≠0:=by intro h;simp [h] at hq
  have hD := (contDiffAt_radialTangentField hq₀ (hV.contDiffAt : ContDiffAt ℝ ∞ V _)).differentiableAt (by simp)
  exact congrArg (fun L:E (n+2)→L[ℝ]ℝ=>L w)
    (((innerSL ℝ b).hasFDerivAt.comp q hD.hasFDerivAt).fderiv)

theorem projectedRegular_frozen_gradient_pair {V:E (n+2)→E (n+2)}
    (hV:ContDiff ℝ ∞ V) (b:E (n+2)) {q:E (n+2)} (hq:‖q‖=1) (w:E (n+2)) :
    ⟪roundGradient (projectedRegular_frozenScalar V b) q,w⟫_ℝ =
      ⟪b,covariantDerivative V q w⟫_ℝ -
        ⟪b,q⟫_ℝ*⟪w,radialTangentField V q⟫_ℝ := by
  have hRad:fderiv ℝ (projectedRegular_frozenScalar V b) q q=0:=by
    rw [projectedRegular_frozen_fderiv hV b hq,fderiv_radialTangentField_self,inner_zero_right]
  have hq₀:q≠0:=by intro h;simp [h] at hq
  have hD := (contDiffAt_radialTangentField hq₀ (hV.contDiffAt : ContDiffAt ℝ ∞ V _)).differentiableAt (by simp)
  rw [roundGradient,roundProjection,inner_gradient_left,hRad,zero_smul,sub_zero,
    inner_gradient_left,projectedRegular_frozen_fderiv hV b hq]
  unfold covariantDerivative
  simp only [ContinuousLinearMap.comp_apply,sphereTangentProjection_apply,
    inner_sub_right,real_inner_smul_right,inner_fderiv_radialTangentField V hD]
  ring

/-- Actual derivative of the frozen scalar component, including precisely
the spherical connection contribution bounded by the original gradient. -/
theorem projectedRegular_frozen_gradient_le {V:E (n+2)→E (n+2)}
    (hV:ContDiff ℝ ∞ V) (b:E (n+2)) (hb:‖b‖≤1) {q:E (n+2)} (hq:‖q‖=1) :
    ‖roundGradient (projectedRegular_frozenScalar V b) q‖≤
      Real.sqrt (tensorNormSquared (covariantDerivative V q))+‖radialTangentField V q‖ := by
  let G:=roundGradient (projectedRegular_frozenScalar V b) q
  let T:=covariantDerivative V q
  let W:=radialTangentField V q
  let L:=Real.sqrt (tensorNormSquared T)
  have hL:0≤L:=Real.sqrt_nonneg _
  have he:‖G‖^2=⟪b,T G⟫_ℝ-⟪b,q⟫_ℝ*⟪G,W⟫_ℝ:=by
    rw [←real_inner_self_eq_norm_sq]
    exact projectedRegular_frozen_gradient_pair hV b hq G
  have hA:|⟪b,T G⟫_ℝ|≤L*‖G‖:=
    (normal_chain_tensor_action_le T G b).trans (by nlinarith [mul_nonneg hL (norm_nonneg G)])
  have hB:|⟪b,q⟫_ℝ|≤1:=by
    simpa only [hq,mul_one] using (abs_real_inner_le_norm b q).trans (by simpa only [hq,mul_one] using hb)
  have hD:|⟪b,q⟫_ℝ*⟪G,W⟫_ℝ|≤‖G‖*‖W‖:=by
    rw [abs_mul]
    exact (mul_le_mul hB (abs_real_inner_le_norm G W) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hh:‖G‖^2≤‖G‖*(L+‖W‖):=by
    nlinarith [he,le_abs_self ⟪b,T G⟫_ℝ,neg_abs_le (⟪b,q⟫_ℝ*⟪G,W⟫_ℝ)]
  change ‖G‖≤L+‖W‖
  by_cases hG:‖G‖=0
  · simpa [hG] using add_nonneg hL (norm_nonneg W)
  · have hG0:0<‖G‖:=lt_of_le_of_ne (norm_nonneg _) (Ne.symm hG)
    exact le_of_mul_le_mul_left (by simpa only [pow_two] using hh) hG0

theorem projectedRegular_frozen_jump (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    {f:Bool→E (n+2)→ℝ} (hf:∀s,ContDiff ℝ ∞ (f s))
    {a b:E (n+2)→ℝ} (hTrace:∀s,EqOn (f s) a M) (hCharge:EqOn b (sphereTraceCharge M c f) M)
    (v:E (n+2)) {q:E (n+2)} (hq:q∈M) :
    projectedRegular_frozenScalar (gradient (f false)) v q-
        projectedRegular_frozenScalar (gradient (f true)) v q =
      b q * ⟪v,outwardSphereNormal M c q⟫_ℝ := by
  rw [projectedRegular_frozen_eq _ _ (hM.2.2.1 q hq),
    projectedRegular_frozen_eq _ _ (hM.2.2.1 q hq),←inner_sub_right,
    roundGradient_jump_of_common_trace hM hc (fun s q _=>(hf s).contDiffAt) hTrace hCharge hq,
    real_inner_smul_right]

theorem projectedRegular_glue_contAt_of_eq (F:Bool→E (n+2)→ℝ) (hF:∀s,Continuous (F s))
    (p:E (n+2)) (hEq:F false p=F true p) :
    ContinuousAt (glueSphereRegions M c F) p := by
  have he:glueSphereRegions M c F p=F true p:=by
    by_cases hh:p∈region M c false <;> simp [glueSphereRegions,hh,hEq]
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨d₀,hd₀,h₀⟩:=Metric.continuousAt_iff.mp (hF false).continuousAt ε hε
  obtain ⟨d₁,hd₁,h₁⟩:=Metric.continuousAt_iff.mp (hF true).continuousAt ε hε
  refine ⟨min d₀ d₁,lt_min hd₀ hd₁,?_⟩
  intro y hy
  rw [he]
  by_cases h:y∈region M c false
  · simpa [glueSphereRegions,h,hEq] using h₀ (hy.trans_le (min_le_left _ _))
  · simpa [glueSphereRegions,h] using h₁ (hy.trans_le (min_le_right _ _))

theorem projectedRegular_glue_contWithin_region (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    (F:Bool→E (n+2)→ℝ) (hF:∀s,Continuous (F s))
    (p:E (n+2)) (s:Bool) (hp:p∈region M c s) :
    ContinuousWithinAt (glueSphereRegions M c F) (unitSphere n) p := by
  obtain ⟨O,hO,hReg⟩:=hc.region_open hM s
  have hOp:p∈O:=(hReg ▸ hp).2
  have hRegNear : ∀ᶠ y in 𝓝[unitSphere n] p,y∈region M c s := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hOp),self_mem_nhdsWithin] with y hy hSphere
    rw [hReg]
    exact ⟨mem_sphere_zero_iff_norm.mpr hSphere,hy⟩
  have hE:glueSphereRegions M c F =ᶠ[𝓝[unitSphere n] p] F s :=
    hRegNear.mono (fun y hy=>eqOn_glueSphereRegions F s hy)
  exact (hF s).continuousAt.continuousWithinAt.congr_of_eventuallyEq hE (eqOn_glueSphereRegions F s hp)
  
end YauGap.Rotation
