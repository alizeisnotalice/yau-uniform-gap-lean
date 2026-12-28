module
public import YauGap.Rotation.SurfaceDivergenceNormal
public import YauGap.Rotation.WedgeTangentialSplit

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

def surfaceRegularizedAngle (n:ℕ)(weight t:ℝ)(k:ℝ→ℝ)(j:ℕ)(s:ℝ):ℝ:=
  surfaceKernelCutoff j s*wedgeAngleScalar n weight t k s

theorem surfaceRegularizedAngle_C1 {weight t:ℝ}{k:ℝ→ℝ}
    (hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))(j:ℕ):
    ContDiff ℝ 1 (surfaceRegularizedAngle n weight t k j):=by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  by_cases hs:s<1
  · exact ((surfaceKernelCutoff_smooth j).of_le (by simp : (1:ℕ∞ω)≤(∞:ℕ∞ω))).contDiffAt.mul
      ((wedgeAngleScalar_C1 (n:=n) hw ht htπ hI).contDiffAt (Iio_mem_nhds hs))
  · have hlt:(1-s)*((j:ℝ)+1)-1<0:=by
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hs))
        (show 0≤(j:ℝ)+1 by positivity)]
    have hC:Continuous (fun z:ℝ=>(1-z)*((j:ℝ)+1)-1):=
      ((continuous_const.sub continuous_id).mul_const _).sub continuous_const
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hC.continuousAt.tendsto (Iio_mem_nhds hlt)] with z hz
    unfold surfaceRegularizedAngle surfaceKernelCutoff
    rw [Real.smoothTransition.zero_of_nonpos hz.le,zero_mul]

theorem surfaceRegularizedAngle_deriv_zero {weight t:ℝ}{k:ℝ→ℝ}
    (htπ:t≤π/2)(j:ℕ){s:ℝ}(hs:s<0):
    deriv (surfaceRegularizedAngle n weight t k j) s=0:=by
  have he:surfaceRegularizedAngle n weight t k j=ᶠ[𝓝 s] fun _=>0:=by
    filter_upwards [Iio_mem_nhds hs] with z hz
    have ht':π/2≤Real.arccos z:=by rw [←arccos_zero];exact arccos_le_arccos (show z<0 from hz).le
    simp [surfaceRegularizedAngle,wedgeAngleScalar,radialCompactGreen_outer n weight t k (htπ.trans ht')]
  rw [he.deriv_eq,deriv_const]

def surfaceRegularizedPotential (M:Set V)(weight t:ℝ)(k:ℝ→ℝ)(G:V→ℝ)(j:ℕ)(x:V):ℝ:=
  ∫ y,G y*surfaceRegularizedAngle n weight t k j ⟪x,y⟫_ℝ∂surfaceMeasure M

/-- Actual globally regularized scalar potential differentiated under the
physical Hausdorff integral at arbitrary output pole, including M. -/
theorem surfaceRegularizedPotential_gradient {M:Set V}(hM:Hypersurface M)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {G:V→ℝ}(hG:ContDiff ℝ 1 G)(j:ℕ)(x:V):
    Integrable (fun y=>(G y*deriv (surfaceRegularizedAngle n weight t k j) ⟪x,y⟫_ℝ) •
      surfaceTangent M x y) (surfaceMeasure M) ∧
    surfaceGradient M (surfaceRegularizedPotential M weight t k G j) x=
      ∫ y,(G y*deriv (surfaceRegularizedAngle n weight t k j) ⟪x,y⟫_ℝ) • surfaceTangent M x y
        ∂surfaceMeasure M:=by
  let F (z y:V):ℝ:=G y*surfaceRegularizedAngle n weight t k j ⟪z,y⟫_ℝ
  let μ:=surfaceMeasure M
  letI:IsFiniteMeasure μ:=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hφ:=surfaceRegularizedAngle_C1 (n:=n) hw ht htπ hI j
  have hF:ContDiff ℝ 1 F.uncurry:=
    (hG.comp contDiff_snd).mul (hφ.comp (contDiff_fst.inner ℝ contDiff_snd))
  have hFin:(μHE[n]:Measure V) M≠⊤:=by
    simpa [μ,surfaceMeasure] using measure_ne_top μ univ
  have hD:=hasFDerivAt_integral_of_contDiffOn (μ:=(μHE[n]:Measure V)) (f:=F) (x₀:=x)
    (ball_mem_nhds x zero_lt_one) hM.1 hFin (Subset.rfl : M⊆M)
    (hF.contDiffOn : ContDiffOn ℝ 1 F.uncurry (ball x 1 ×ˢ M))
  have hD':HasFDerivAt (surfaceRegularizedPotential M weight t k G j)
      (∫ y,fderiv ℝ (fun z=>F z y) x∂μ) x:=hD
  have hC0:=(hF.contDiffOn : ContDiffOn ℝ 1 F.uncurry (ball x 1 ×ˢ M)).fderiv_left (n:=0) isOpen_ball
  have hC:ContinuousOn (fun y=>fderiv ℝ (fun z=>F z y) x) M:=
    hC0.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy=>⟨mem_ball_self zero_lt_one,hy⟩)
  have hDI:Integrable (fun y=>fderiv ℝ (fun z=>F z y) x) μ:=by
    have hh:=hC.integrableOn_compact (μ:=μ) hM.1
    simpa only [μ,IntegrableOn,surfaceMeasure,Measure.restrict_restrict hM.1.measurableSet,inter_self] using hh
  let L:=(surfaceTangent M x).comp
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL (g:V→ℝ):surfaceGradient M g x=L (fderiv ℝ g x):=rfl
  have hpoint(y:V):L (fderiv ℝ (fun z=>F z y) x)=
      (G y*deriv (surfaceRegularizedAngle n weight t k j) ⟪x,y⟫_ℝ) • surfaceTangent M x y:=by
    have he:=((hφ.differentiable_one _).hasDerivAt.comp_hasFDerivAt x (innerSL ℝ y).hasFDerivAt).const_mul (G y)
    have hEq:(fun z=>F z y)=fun z=>G y*(surfaceRegularizedAngle n weight t k j ∘ (innerSL ℝ y)) z:=by
      funext z
      change G y*surfaceRegularizedAngle n weight t k j ⟪z,y⟫_ℝ=G y*surfaceRegularizedAngle n weight t k j ⟪y,z⟫_ℝ
      rw [real_inner_comm y z]
    rw [hEq,he.fderiv]
    have hR:∀ a:ℝ,L (a • innerSL ℝ y)=a • surfaceTangent M x y:=by
      intro a
      rw [map_smul]
      congr 1
      change surfaceTangent M x ((InnerProductSpace.toDual ℝ V).symm (innerSL ℝ y))=surfaceTangent M x y
      congr 1
      apply ext_inner_right ℝ
      intro w
      rw [InnerProductSpace.toDual_symm_apply,innerSL_apply_apply]
    change L ((G y) • ((deriv (surfaceRegularizedAngle n weight t k j) ⟪y,x⟫_ℝ) • innerSL ℝ y))=_
    rw [smul_smul,hR,real_inner_comm y x]
  refine ⟨(L.integrable_comp hDI).congr (ae_of_all _ hpoint),?_⟩
  rw [hL,hD'.fderiv,←L.integral_comp_comm hDI]
  exact integral_congr_ae (ae_of_all _ hpoint)

end YauGap.Rotation
