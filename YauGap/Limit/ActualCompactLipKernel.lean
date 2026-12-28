module
public import YauGap.Limit.ActualPoissonLipTraceBridge
public import YauGap.Rotation.AngularScaleGeometryCompactCanonical
public import YauGap.Hodge.ActualProductTestTraceData

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling
namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n

/-- The integrated tangential remainder written in the two genuine
intrinsic Sobolev slots. This expression agrees with the classical
remainder on smooth sources, and is meaningful for the actual
Lipschitz charge without taking an ambient derivative on the wall. -/
def actualCompactLipRemainder (M:Set V)(x v:V)(f:V→ℝ)(d:V→V)(y:V):ℝ:=
  let a:=wedgeTransportCoeff x v
  f y*((n:ℝ)*⟪v,y⟫_ℝ-(n:ℝ)*a y*⟪x,y⟫_ℝ+⟪surfaceGradient M a y,x⟫_ℝ)+
    ⟪d y,a y • x-v⟫_ℝ

theorem actualCompactLipRemainder_smooth (M:Set V)(x v:V){f:V→ℝ}
    (hf:ContDiff ℝ 1 f)(y:V):
    actualCompactLipRemainder M x v f (surfaceGradient M f) y=
      surfaceKernelRemainder M x v f y:=by
  unfold actualCompactLipRemainder surfaceKernelRemainder
  dsimp only
  rw [local_surfaceGradient_product M _ _ y (hf.differentiable_one y)
    ((wedgeTransportCoeff_smooth x v).differentiable (by simp) y)]
  simp only [inner_sub_right,real_inner_smul_right,inner_add_left,real_inner_smul_left]
  ring

def actualCompactLipTangent (M:Set V)(weight t:ℝ)(k:ℝ→ℝ)(f:V→ℝ)(d:V→V)(x:V):V:=
  ∑ i:Fin (n+2),(∫ y,wedgeActualGreen weight t k x y*actualCompactLipRemainder
    M x (coordinateVector i) f d y∂surfaceMeasure M) • coordinateVector i

def actualCompactLipTrace (M:Set V)(c:Round n→Bool)
    (weight t:ℝ)(k:ℝ→ℝ)(f:V→ℝ)(d:V→V)(x:V):V:=
  -surfaceTangent M x (actualCompactLipTangent M weight t k f d x)+
    ∫ y,f y • surfaceKernelNormalLimit M c weight t k x y∂surfaceMeasure M

theorem actualCompactLipTrace_smooth (M:Set V)(c:Round n→Bool)
    (weight t:ℝ)(k:ℝ→ℝ){f:V→ℝ}(hf:ContDiff ℝ 1 f):
    actualCompactLipTrace M c weight t k f (surfaceGradient M f)=surfaceKernelTraceGradient M c weight t k f:=by
  funext x
  unfold actualCompactLipTrace actualCompactLipTangent surfaceKernelTraceGradient surfaceKernelTangentLimit
  simp_rw [actualCompactLipRemainder_smooth M _ _ hf]

/-- Fixed-surface absolute integrability of the actual transported normal
kernel. Its singularity is only order one, by actual smooth normal
geometry; regularized kernels give genuine measurability. -/
theorem actualCompactLipNormal_integrable (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:2≤n)
    {weight t D E:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hD:0≤D)(hE:0≤E)(hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    {x:V}(hx:x∈M):
    Integrable (surfaceKernelNormalLimit M c weight t k x) (surfaceMeasure M):=by
  let μ:=surfaceMeasure M
  obtain ⟨κ,hκ,hGrowth⟩:=surfaceDivergence_global_growth hM
  obtain ⟨C,hC⟩:=surfaceDivergence_normal_lipschitz hM hc
  obtain ⟨B,hB,hDer⟩:=surfaceDivergence_transition_deriv_bound
  let C₁:ℝ:=((C:ℝ)+2)*(4*B*D+E)
  let J(j:ℕ):V→V:=surfaceKernelNormalError M c weight t k j x
  let L:=surfaceKernelNormalLimit M c weight t k x
  have hMems:∀ᵐ y∂μ,y∈M:=ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet
  have hne:∀ᵐ y∂μ,y≠x:=by
    rw [ae_iff];simpa [μ] using Absorption.surfaceMeasure_singleton (by omega:0<n) M x
  have hlim:∀ᵐ y∂μ,Tendsto (fun j=>J j y) atTop (𝓝 (L y)):=by
    filter_upwards [hMems,hne] with y hy hxy
    apply tendsto_const_nhds.congr'
    filter_upwards [surfaceKernelNormalError_eventually_eq hM hc hw ht htπ hI hx hy hxy.symm] with j hj
    exact hj.symm
  have hMeas:AEStronglyMeasurable L μ:=aestronglyMeasurable_of_tendsto_ae atTop
    (fun j=>surfaceKernelNormalError_aestronglyMeasurable hM hc hw ht htπ hI x j) hlim
  have hI':=surfaceDivergence_order_row_integrable μ (n-1) ht hκ x (fun s hs _=>by
    simpa only [Nat.sub_add_cancel (by omega:1≤n)] using hGrowth x s hs)
  refine Integrable.mono' (hI'.const_mul C₁) hMeas ?_
  filter_upwards [hMems,hne,hlim] with y hy hxy hT
  exact le_of_tendsto hT.norm (Eventually.of_forall fun j=>
    surfaceKernelNormalError_bound hM hn hc hC hw ht htπ hD hE hB hI hK hKd hDer hx hy hxy.symm j)

end YauGap.Limit
