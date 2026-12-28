module
public import YauGap.Hodge.ActualProductTestTraceSum
public import YauGap.Rotation.ProjectorVariableActualResidual
public import YauGap.Frequency.PhysicalHodgeIntegral

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
  YauGap.Resolvent YauGap.Normal YauGap.Frequency YauGap.Normalization YauGap.Intrinsic
variable {n:ℕ} {M:Set (E (n+2))}
local notation "V" => LocalAmbient n

/-- Both trace slots of the identical compact-potential scalar
approximation converge strongly in actual geometric L². -/
theorem actualProduct_trace_strong (hM:Hypersurface M){f:V→ℝ}{d:V→V}
    (P:ActualProductTraceData M f d):
    ∃(v:ScalarL2 M)(J:VectorL2 M),
      (v:V→ℝ)=ᵐ[surfaceMeasure M] f∧(J:V→V)=ᵐ[surfaceMeasure M] d∧
      Tendsto (fun j=>surfaceL2 hM (P.u j) (P.smooth j).continuous) atTop (𝓝 v)∧
      Tendsto (fun j=>surfaceGradientL2 hM (P.u j) ((P.smooth j).of_le (by simp))) atTop (𝓝 J):=by
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hMems:∀ᵐ x∂surfaceMeasure M,x∈M:=ae_restrict_mem hM.1.measurableSet
  let v(j:ℕ):ScalarL2 M:=surfaceL2 hM (P.u j) (P.smooth j).continuous
  let J(j:ℕ):VectorL2 M:=surfaceGradientL2 hM (P.u j) ((P.smooth j).of_le (by simp))
  have hvRep:∀ᵐ x∂surfaceMeasure M,∀j,v j x=P.u j x:=
    ae_all_iff.mpr fun j=>surfaceL2_ae hM _ (P.smooth j).continuous
  have hJRep:∀ᵐ x∂surfaceMeasure M,∀j,J j x=surfaceGradient M (P.u j) x:=
    ae_all_iff.mpr fun j=>surfaceGradientL2_ae hM _ ((P.smooth j).of_le (by simp))
  obtain ⟨v0,hv0,hv⟩:=actualProduct_L2_of_uniform_ae v f
    (by filter_upwards[hvRep,hMems] with x hx hm
        exact (P.value_limit x (hM.2.2.1 x hm)).congr (fun j=>(hx j).symm))
    (C:=P.B) (by intro j;filter_upwards[hvRep,hMems] with x hx hm;rw[hx];exact P.value_bound j x (hM.2.2.1 x hm))
  obtain ⟨J0,hJ0,hJ⟩:=actualProduct_L2_of_uniform_ae J d
    (by filter_upwards[hJRep,P.trace_limit] with x hx hP;exact hP.congr (fun j=>(hx j).symm))
    (C:=P.T) (by intro j;filter_upwards[hJRep,hMems] with x hx hm;rw[hx];exact P.trace_bound j x hm)
  exact ⟨v0,J0,hv0,hJ0,hv,hJ⟩

/-- Weak trace residual estimate using the actual smooth approximants of
the compact potential product. The residual is bounded by the actual
physical test derivative energy, not by its approximation constants. -/
theorem actualProduct_trace_residual (hM:Hypersurface M)(hn:0<n)
    {f:V→ℝ}{d:V→V}(P:ActualProductTraceData M f d)
    (u:SmoothPhysicalTrace n)(hu:u.vec hM∈centered hM)
    {κ:ℝ}(hκ:0<κ):
    |κ*((∫x,⟪d x,surfaceGradient M u.value x⟫_ℝ∂surfaceMeasure M)-
      (n:ℝ)/2*(∫x,f x*u.value x∂surfaceMeasure M))|≤
      Real.sqrt (κ*(∫x,‖d x‖^2∂surfaceMeasure M))*
      Real.sqrt (centeredIntrinsicDefect M (ENNReal.ofReal κ•surfaceMeasure M) ((n:ℝ)/2) u.value):=by
  obtain ⟨v,J,hv,hJ,hvL,hJL⟩:=actualProduct_trace_strong hM P
  let p(j:ℕ):SmoothPhysicalTrace n:=⟨P.u j,P.smooth j⟩
  let vj (j:ℕ):ScalarL2 M:=surfaceL2 hM (P.u j) (P.smooth j).continuous
  let z(j:ℕ):VectorL2 M:=surfaceGradientL2 hM (P.u j) ((P.smooth j).of_le (by simp))
  let S:=surfaceL2 hM u.value u.smooth.continuous
  let Z:=surfaceGradientL2 hM u.value (u.smooth.of_le (by simp))
  have hInnerD(j:ℕ):⟪z j,Z⟫_ℝ=dirichletForm M (P.u j) u.value:=by
    rw[L2.inner_def]
    apply integral_congr_ae
    filter_upwards[surfaceGradientL2_ae hM (P.u j) ((P.smooth j).of_le (by simp)),
      surfaceGradientL2_ae hM u.value (u.smooth.of_le (by simp))] with x h1 h2
    change ⟪z j x,Z x⟫_ℝ=_
    rw[h1,h2]
  have hInnerS(j:ℕ):⟪vj j,S⟫_ℝ=surfaceInner M (P.u j) u.value:=by
    rw[L2.inner_def]
    apply integral_congr_ae
    filter_upwards[surfaceL2_ae hM (P.u j) (P.smooth j).continuous,
      surfaceL2_ae hM u.value u.smooth.continuous] with x h1 h2
    change ⟪vj j x,S x⟫_ℝ=_
    rw[h1,h2]
    simp [Real.inner_apply, mul_comm]
  have hJD:⟪J,Z⟫_ℝ=∫x,⟪d x,surfaceGradient M u.value x⟫_ℝ∂surfaceMeasure M:=by
    rw[L2.inner_def]
    apply integral_congr_ae
    filter_upwards[hJ,surfaceGradientL2_ae hM u.value (u.smooth.of_le (by simp))] with x h1 h2
    change ⟪J x,Z x⟫_ℝ=_
    rw[h1,h2]
  have hVS:⟪v,S⟫_ℝ=∫x,f x*u.value x∂surfaceMeasure M:=by
    rw[L2.inner_def]
    apply integral_congr_ae
    filter_upwards[hv,surfaceL2_ae hM u.value u.smooth.continuous] with x h1 h2
    change ⟪v x,S x⟫_ℝ=_
    rw[h1,h2]
    simp [Real.inner_apply, mul_comm]
  have hSq(j:ℕ):‖z j‖^2=dirichletEnergy M (P.u j):=by
    rw[←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards[surfaceGradientL2_ae hM (P.u j) ((P.smooth j).of_le (by simp))] with x hx
    change ⟪z j x,z j x⟫_ℝ=_
    rw[hx,real_inner_self_eq_norm_sq]
  rw[←hJD,←hVS,←actualProduct_L2_norm_sq J hJ]
  have hLeft:Tendsto (fun j=>|κ*thresholdForm M (P.u j) u.value|) atTop
      (𝓝 |κ*(⟪J,Z⟫_ℝ-(n:ℝ)/2*⟪v,S⟫_ℝ)|):=by
    simp_rw[thresholdForm,←hInnerD,←hInnerS]
    exact ((((hJL.inner tendsto_const_nhds).sub ((hvL.inner tendsto_const_nhds).const_mul ((n:ℝ)/2))).const_mul κ)).abs
  have hRight:Tendsto (fun j=>Real.sqrt (κ*dirichletEnergy M (P.u j))*
      Real.sqrt (centeredIntrinsicDefect M (ENNReal.ofReal κ•surfaceMeasure M) ((n:ℝ)/2) u.value)) atTop
      (𝓝 (Real.sqrt (κ*‖J‖^2)*Real.sqrt (centeredIntrinsicDefect M (ENNReal.ofReal κ•surfaceMeasure M) ((n:ℝ)/2) u.value))):=by
    simp_rw[←hSq]
    exact (((hJL.norm.pow 2).const_mul κ).sqrt).mul_const _
  exact le_of_tendsto_of_tendsto hLeft hRight (Eventually.of_forall fun j=>projectorVariable_cross_residual hM hn hκ (p j) u hu)

end YauGap.Hodge
