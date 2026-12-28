module
public import YauGap.Limit.ActualCompactLipPointwise

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Differentiation in the actual output coordinate only, then wall
projection. This is valid for a continuous input density. -/
theorem actualProduct_regularized_trace_gradient {M:Set V}(hM:Hypersurface M)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {G:V→ℝ}(hG:Continuous G)(j:ℕ){x:V}(hx:x∈M):
    surfaceGradient M (surfaceRegularizedPotential M weight t k G j) x=
      ∫ y,G y•(deriv (surfaceRegularizedAngle n weight t k j) ⟪x,y⟫_ℝ•surfaceTangent M x y)∂surfaceMeasure M:=by
  have h:=actualProduct_regularized_continuous_charge hM hw ht htπ hI hG j
  have hp(f:V→ℝ):surfaceTangent M x (roundGradient f x)=surfaceGradient M f x:=by
    unfold roundGradient roundProjection surfaceGradient
    rw[map_sub,map_smul,surfaceTangent_position_zero hM hx,smul_zero,sub_zero]
  rw[←hp,(h.2 x).2,←(surfaceTangent M x).integral_comp_comm (h.2 x).1]
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by
    change surfaceTangent M x ((G y*deriv (surfaceRegularizedAngle n weight t k j) ⟪x,y⟫_ℝ)•sphereTangentProjection x y)=_
    rw[map_smul,sphereTangentProjection_apply,map_sub,map_smul,surfaceTangent_position_zero hM hx,smul_zero,sub_zero]
    exact (smul_smul _ _ _).symm

/-- At a fixed regularization parameter the original Lipschitz
density and its actual Sobolev wall derivative give exactly the
integrated-by-parts tangential remainder and the projected normal
term. No differentiability of the density is required. -/
theorem actualProduct_regularized_lip_identity {M:Set V}(hM:Hypersurface M)
    {c:Round n→Bool}(hc:GlobalSides (wall M) c)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {G:V→ℝ}(hG:Continuous G)(P:ActualProductScalarData M G)(j:ℕ){x:V}(hx:x∈M):
    surfaceGradient M (surfaceRegularizedPotential M weight t k G j) x=
      -surfaceTangent M x (∑ i:Fin (n+2),(∫y,surfaceKernelRegularized weight t k x j y*
        actualCompactLipRemainder M x (coordinateVector i) G (intrinsicTraceGradient M G) y∂surfaceMeasure M)•coordinateVector i)+
        ∫y,G y•surfaceKernelNormalError M c weight t k j x y∂surfaceMeasure M:=by
  let μ:=surfaceMeasure M
  letI:IsFiniteMeasure μ:=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let J:=surfaceKernelRegularized weight t k x j
  let N:=surfaceKernelNormalError M c weight t k j x
  let V₀(y:V):V:=deriv (surfaceRegularizedAngle n weight t k j) ⟪x,y⟫_ℝ•surfaceTangent M x y
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hJ:=surfaceKernelRegularized_C1 hw ht htπ hI x j
  have hJI:Integrable J μ:=surface_integrable_of_continuousOn hM hJ.continuous.continuousOn
  have hV₀c:Continuous V₀:=(((surfaceRegularizedAngle_C1 (n:=n) hw ht htπ hI j).continuous_deriv (by simp)).comp
      (innerSL ℝ x).continuous).smul (surfaceTangent M x).continuous
  have hV₀:Integrable V₀ μ:=by
    have h:=hV₀c.continuousOn.integrableOn_compact (μ:=μ) hM.1
    simpa only[μ,IntegrableOn,surfaceMeasure,Measure.restrict_restrict hM.1.measurableSet,Set.inter_self] using h
  let Gs(l:ℕ):V→ℝ:=P.u l
  let f(l:ℕ):V:=surfaceGradient M (surfaceRegularizedPotential M weight t k (Gs l) j) x
  have hL:Tendsto f atTop (𝓝 (surfaceGradient M (surfaceRegularizedPotential M weight t k G j) x)):=by
    rw[actualProduct_regularized_trace_gradient hM hw ht htπ hI hG j hx]
    have hEq(l:ℕ):f l=∫y,Gs l y•V₀ y∂μ:=
      actualProduct_regularized_trace_gradient hM hw ht htπ hI (P.smooth l).continuous j hx
    rw[show f=(fun l=>∫y,Gs l y•V₀ y∂μ) from funext hEq]
    exact actualCompactLip_value_smul_limit hM P hV₀
  have hNI:Integrable N μ:=by
    -- For a fixed parameter this kernel is the difference of two
    -- integrable projections of continuous compactly supported kernels.
    have hV:=surfaceKernelRegularized_vector_integrable hM x (hM.2.2.1 x hx) hJ
      (contDiff_const (c:=(1:ℝ))) (fun y _=>surfaceKernelRegularized_support htπ x y j)
    have hv:Integrable (fun y=>directSphereTransport y x (surfaceGradient M J y)) μ:=by simpa only[one_smul] using hV
    have htV:Integrable (fun y=>surfaceTangent M x (directSphereTransport y x (surfaceGradient M J y))) μ:=
      (surfaceTangent M x).integrable_comp hv
    refine (hV₀.add htV).congr ?_
    filter_upwards[ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    have he:=surfaceKernelRegularized_gradient_split hM hc hw ht htπ hI hx hy j
    have he':V₀ y= -surfaceTangent M x (directSphereTransport y x (surfaceGradient M J y))+N y:=by
      simpa only[V₀,J,N,surfaceKernelNormalError,sub_eq_add_neg,neg_smul] using he
    change V₀ y+surfaceTangent M x (directSphereTransport y x (surfaceGradient M J y))=N y
    rw[he']
    abel
  have hE(l:ℕ):f l= -surfaceTangent M x
      (∑i:Fin (n+2),(∫y,J y*surfaceKernelRemainder M x (coordinateVector i) (Gs l) y∂μ)•coordinateVector i)+
      ∫y,Gs l y•N y∂μ:=by
    unfold f
    rw[surfaceRegularizedPotential_gradient_split hM hc hw ht htπ hI ((P.smooth l).of_le (by simp)) j hx]
    let Z(y:V):V:=Gs l y•directSphereTransport y x (surfaceGradient M J y)
    have hZ:Integrable Z μ:=surfaceKernelRegularized_vector_integrable hM x (hM.2.2.1 x hx)
      hJ ((P.smooth l).of_le (by simp)) (fun y _=>surfaceKernelRegularized_support htπ x y j)
    have hZe:(∫y,Z y∂μ)=∑ i:Fin (n+2),(∫y,J y*surfaceKernelRemainder M x (coordinateVector i) (Gs l) y∂μ)•coordinateVector i:=by
      calc
        (∫y,Z y∂μ)=∑i,⟪e i,∫y,Z y∂μ⟫_ℝ•e i:=(e.sum_repr' _).symm
        _=∑i,(∫y,J y*surfaceKernelRemainder M x (coordinateVector i) (Gs l) y∂μ)•coordinateVector i:=by
          apply sum_congr rfl
          intro i _
          congr 1
          rw[←integral_inner hZ]
          calc
            _=(∫y,⟪Z y,e i⟫_ℝ∂μ):=integral_congr_ae (ae_of_all _ fun _=>real_inner_comm _ _)
            _=_:=surfaceKernel_pair_regularized hM x (e i) (hM.2.2.1 x hx) hJ
                  (surfaceKernelRegularized_compact weight t k x j) ((P.smooth l).of_le (by simp))
                  (fun y _=>surfaceKernelRegularized_support htπ x y j)
    change -surfaceTangent M x (∫y,Z y∂μ)+(∫y,Gs l y•N y∂μ)=_
    rw[hZe]
  have hT:=tendsto_finsetSum (univ:Finset (Fin (n+2))) (fun i _=>
    (actualCompactLipRemainder_integral_limit hM P x (coordinateVector i) hJI).smul_const (coordinateVector i))
  have hN:=actualCompactLip_value_smul_limit hM P hNI
  have hh:=(((surfaceTangent M x).continuous.tendsto _).comp hT).neg.add hN
  have hh':Tendsto f atTop _:=hh.congr (fun l=>(hE l).symm)
  exact tendsto_nhds_unique hL hh'

end YauGap.Hodge
