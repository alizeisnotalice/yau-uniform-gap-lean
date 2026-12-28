module

public import YauGap.Hodge.ActualProductTestPotentialGradient

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap Real
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Only the output coordinate is differentiated. The source density
need only be continuous, in particular the actual Lipschitz cutoff
charge, not smooth. -/
theorem actualProduct_regularized_continuous_charge {M:Set V}(hM:Hypersurface M)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {G:V→ℝ}(hG:Continuous G)(j:ℕ):
    ContDiff ℝ 1 (surfaceRegularizedPotential M weight t k G j)∧
    ∀x:V,Integrable (fun y=>(G y*deriv (surfaceRegularizedAngle n weight t k j) ⟪x,y⟫_ℝ)•
      sphereTangentProjection x y) (surfaceMeasure M)∧
    roundGradient (surfaceRegularizedPotential M weight t k G j) x=
      ∫ y,(G y*deriv (surfaceRegularizedAngle n weight t k j) ⟪x,y⟫_ℝ)•sphereTangentProjection x y
        ∂surfaceMeasure M:=by
  let φ:=surfaceRegularizedAngle n weight t k j
  let F (x y:V):ℝ:=G y*φ ⟪x,y⟫_ℝ
  let D (x y:V):V→L[ℝ] ℝ:=(G y*deriv φ ⟪x,y⟫_ℝ)•innerSL ℝ y
  let μ:=surfaceMeasure M
  letI:IsFiniteMeasure μ:=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hφ:=surfaceRegularizedAngle_C1 (n:=n) hw ht htπ hI j
  have hFc:Continuous F.uncurry:=(hG.comp continuous_snd).mul (hφ.continuous.comp (continuous_fst.inner continuous_snd))
  have hDc:Continuous D.uncurry:=
    ((hG.comp continuous_snd).mul ((hφ.continuous_deriv (by simp)).comp (continuous_fst.inner continuous_snd))).smul
      ((innerSL ℝ).continuous.comp continuous_snd)
  have hD(x y:V):HasFDerivAt (fun z=>F z y) (D x y) x:=by
    have hh:=((hφ.differentiable_one ((innerSL ℝ y) x)).hasDerivAt.comp_hasFDerivAt x (innerSL ℝ y).hasFDerivAt).const_mul (G y)
    have he:(fun z=>F z y)=fun z=>G y*(φ ∘ (innerSL ℝ y)) z:=by
      funext z;change G y*φ ⟪z,y⟫_ℝ=G y*φ ⟪y,z⟫_ℝ
      rw[real_inner_comm y z]
    rw[he]
    simpa only[innerSL_apply_apply,real_inner_comm x y,smul_smul,D] using hh
  have hFin:(μHE[n]:Measure V) M≠⊤:=by simpa[μ,surfaceMeasure] using measure_ne_top μ univ
  have hDF(x:V):HasFDerivAt (surfaceRegularizedPotential M weight t k G j)
      (∫y,D x y∂μ) x:=by
    have h:=hasFDerivAt_integral_of_continuousOn_fderiv
      (μ:=(μHE[n]:Measure V)) (F:=F) (u:=Set.univ) (x₀:=x) univ_mem hM.1 hM.1.measurableSet hFin Subset.rfl
      hFc.continuousOn (fun y _ z _=>(hD z y).differentiableAt.differentiableWithinAt)
      (by
        have he:(fun p:V×V=>fderiv ℝ (fun z=>F z p.2) p.1)=D.uncurry:=funext fun p=>(hD p.1 p.2).fderiv
        rw[he];exact hDc.continuousOn)
    simp_rw[(hD x _).fderiv] at h
    exact h
  have hDI:Continuous (fun x:V=>∫y,D x y∂μ):=by
    have he:μ.restrict M=μ:=by dsimp[μ,surfaceMeasure];rw[Measure.restrict_restrict hM.1.measurableSet,Set.inter_self]
    rw[←he]
    exact continuous_parametric_integral_of_continuous (μ:=μ) hDc hM.1
  refine ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨_,hDI,hDF⟩,?_⟩
  intro x
  have hC:ContinuousOn (D x) M:=(hDc.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hI':Integrable (D x) μ:=by
    have h:=hC.integrableOn_compact (μ:=μ) hM.1
    simpa only[μ,IntegrableOn,surfaceMeasure,Measure.restrict_restrict hM.1.measurableSet,Set.inter_self] using h
  let L:=(sphereTangentProjection x).comp
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL (f:V→ℝ):roundGradient f x=L (fderiv ℝ f x):=by
    change roundProjection x (gradient f x)=sphereTangentProjection x (gradient f x)
    rw[sphereTangentProjection_apply,roundProjection,real_inner_comm x _]
  have hpt(y:V):L (D x y)=(G y*deriv φ ⟪x,y⟫_ℝ)•sphereTangentProjection x y:=by
    unfold D
    rw[map_smul]
    congr 1
    change sphereTangentProjection x ((InnerProductSpace.toDual ℝ V).symm (innerSL ℝ y))=sphereTangentProjection x y
    congr 1
    apply ext_inner_right ℝ
    intro w
    rw[InnerProductSpace.toDual_symm_apply,innerSL_apply_apply]
  refine ⟨(L.integrable_comp hI').congr (ae_of_all _ hpt),?_⟩
  rw[hL,(hDF x).fderiv,←L.integral_comp_comm hI']
  exact integral_congr_ae (ae_of_all _ hpt)

end YauGap.Hodge
