module
public import YauGap.Rotation.ExponentialCompactTraceLp

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
open Geometry Hodge Sampling

variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem angularScale_surfaceGradient_sub (M:Set V){f g:V→ℝ}{x:V}
    (hf:DifferentiableAt ℝ f x)(hg:DifferentiableAt ℝ g x):
    surfaceGradient M (fun y=>f y-g y) x=surfaceGradient M f x-surfaceGradient M g x:=by
  have hd:fderiv ℝ (fun y=>f y-g y) x=fderiv ℝ f x-fderiv ℝ g x:=(hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  unfold surfaceGradient gradient
  rw [hd,map_sub,map_sub]

/-- The actual regularized physical integral is linear in the charge.
This exact pointwise identity (and its differentiated version) passes
to the true unregularized scalar and gradient limits on the fixed M. -/
theorem angularScale_compact_regularized_sub {M:Set V}(hM:Hypersurface M)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {f g:V→ℝ}(hf:ContDiff ℝ 1 f)(hg:ContDiff ℝ 1 g)(j:ℕ):
    surfaceRegularizedPotential M weight t k (fun y=>f y-g y) j=
      fun x=>surfaceRegularizedPotential M weight t k f j x-surfaceRegularizedPotential M weight t k g j x:=by
  funext x
  let H(y:V):=surfaceRegularizedAngle n weight t k j ⟪x,y⟫_ℝ
  have hH:Continuous H:=(surfaceRegularizedAngle_C1 (n:=n) hw ht htπ hI j).continuous.comp ((innerSL ℝ x).continuous)
  have hfI:Integrable (fun y=>f y*H y) (surfaceMeasure M):=
    surface_integrable_of_continuousOn hM (hf.continuous.mul hH).continuousOn
  have hgI:Integrable (fun y=>g y*H y) (surfaceMeasure M):=
    surface_integrable_of_continuousOn hM (hg.continuous.mul hH).continuousOn
  unfold surfaceRegularizedPotential
  change (∫ y,(f y-g y)*H y∂surfaceMeasure M)=_
  simp_rw [sub_mul]
  exact integral_sub hfI hgI

theorem angularScale_compact_linear_sub {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {weight t D E κ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hD:0≤D)(hE:0≤E)(hκ:0≤κ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    (hGrowth:∀x s,0<s→s≤t→surfaceMeasure M (ball x s)≤ENNReal.ofReal (κ*s^n))
    {f g:V→ℝ}(hf:ContDiff ℝ 1 f)(hg:ContDiff ℝ 1 g){x:V}(hx:x∈M):
    wedgeActualPotential M weight t k (fun y=>f y-g y) x=
      wedgeActualPotential M weight t k f x-wedgeActualPotential M weight t k g x ∧
    surfaceKernelTraceGradient M c weight t k (fun y=>f y-g y) x=
      surfaceKernelTraceGradient M c weight t k f x-surfaceKernelTraceGradient M c weight t k g x:=by
  have hRow(s:ℝ)(hs:0<s)(hst:s≤t):((surfaceMeasure M).restrict univ) (ball x s)≤ENNReal.ofReal (κ*s^n):=by
    simpa only [Measure.restrict_univ] using hGrowth x s hs hst
  have hS(Y:V→ℝ)(hy:ContDiff ℝ 1 Y):
      Tendsto (fun j=>surfaceRegularizedPotential M weight t k Y j x) atTop
        (𝓝 (wedgeActualPotential M weight t k Y x)) :=
    surfaceRegularizedPotential_pointwise hM hn hw ht htπ hD hκ hI hK (hM.2.2.1 x hx) hy
      MeasurableSet.univ (fun y _ h=>False.elim (h (mem_univ y))) hRow
  have hG(Y:V→ℝ)(hy:ContDiff ℝ 1 Y):
      Tendsto (fun j=>surfaceGradient M (surfaceRegularizedPotential M weight t k Y j) x) atTop
        (𝓝 (surfaceKernelTraceGradient M c weight t k Y x)):=
    surfaceKernelTraceGradient_pointwise hM hn hc hw ht htπ hD hE hκ hI hK hKd hx hy
      MeasurableSet.univ (fun y _ h=>False.elim (h (mem_univ y))) hRow
  have hfg:ContDiff ℝ 1 (fun y=>f y-g y):=hf.sub hg
  have hReg(j:ℕ):surfaceRegularizedPotential M weight t k (fun y=>f y-g y) j=
      fun y=>surfaceRegularizedPotential M weight t k f j y-surfaceRegularizedPotential M weight t k g j y:=
    angularScale_compact_regularized_sub hM hw ht htπ hI hf hg j
  constructor
  · apply tendsto_nhds_unique (hS _ hfg)
    apply ((hS f hf).sub (hS g hg)).congr'
    exact Eventually.of_forall (fun j=>congrFun (hReg j).symm x)
  · apply tendsto_nhds_unique (hG _ hfg)
    apply ((hG f hf).sub (hG g hg)).congr'
    exact Eventually.of_forall (fun j=>by
      change surfaceGradient M (surfaceRegularizedPotential M weight t k f j) x-
        surfaceGradient M (surfaceRegularizedPotential M weight t k g j) x=
          surfaceGradient M (surfaceRegularizedPotential M weight t k (fun y=>f y-g y) j) x
      rw [hReg j]
      symm
      exact angularScale_surfaceGradient_sub M
        ((surfaceRegularizedPotential_contDiff hM hw ht htπ hI hf j).differentiable_one x)
        ((surfaceRegularizedPotential_contDiff hM hw ht htπ hI hg j).differentiable_one x))

end YauGap.Rotation
