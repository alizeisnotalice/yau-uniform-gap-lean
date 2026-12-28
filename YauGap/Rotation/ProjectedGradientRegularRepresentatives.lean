module
public import YauGap.Rotation.ProjectedGradientRegularPatch
public import YauGap.Limit.RescaledJumpPullback
public import YauGap.Hodge.StressNorm

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation
set_option maxHeartbeats 1000000
open Geometry Harmonic Hodge Separation Sampling Limit

variable {n:ℕ}{M:Set (E (n+2))}{c:Round n→Bool}
local notation "V" => E (n+2)

theorem projectedRegular_wedge_norm_measurable {Z:Type*} [MeasurableSpace Z]
    (N W:Z→V) (hN:Measurable N) (hW:Measurable W) :
    Measurable (fun p=>‖rootWedgeTangential (N p) (W p)‖) := by
  have hdot:Measurable (fun p=>⟪N p,W p⟫_ℝ):=hN.inner hW
  have hSmul:Measurable (fun p=>(⟪N p,W p⟫_ℝ) • N p):=hdot.smul hN
  exact (hW.sub hSmul).norm

/-- Borel representatives of all three physical densities used in the
regular projected-gradient estimate. Their equality is proved on their
actual supports, not inferred by an ambient-a.e. argument. -/
theorem projectedRegular_exists_representatives (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    (f:Bool→V→ℝ) (hf:∀s,ContDiff ℝ ∞ (f s)) (b:V→ℝ) (hCharge:EqOn b (sphereTraceCharge M c f) M) :
    ∃ (g F:V→ℝ≥0∞) (A:V→V→ℝ≥0∞),
      Measurable g ∧ Measurable F ∧ Measurable (Function.uncurry A) ∧
      (∀y∈M,g y=ENNReal.ofReal ‖surfaceGradient M (f true) y‖) ∧
      (∀z∈unitSphere n\M,F z=ENNReal.ofReal (projectedRegular_bulkSize M c f z)) ∧
      (∀y∈M,∀z∈M,A y z=ENNReal.ofReal (projectedRegular_jumpSize M c b y z)) := by
  classical
  let g:V→ℝ≥0∞:=fun y=>ENNReal.ofReal ‖surfaceGradient M (f true) y‖
  have hg:Measurable g:=by
    have hGrad:Measurable (fun y:V=>gradient (f true) y):=(smooth_gradient_contDiff (hf true)).continuous.measurable
    exact ((surfaceTangent_joint_measurable_projDist hM).comp (measurable_id.prodMk hGrad)).norm.ennreal_ofReal
  let T:=fun s (q:V)=>Real.sqrt (tensorNormSquared (covariantDerivative (gradient (f s)) q))+
    ‖radialTangentField (gradient (f s)) q‖
  have hT(s:Bool):ContinuousOn (T s) (unitSphere n):=by
    intro q hq
    have hq0:q≠0:=by intro h; simp [h] at hq
    have hR:=contDiffAt_radialTangentField hq0 ((smooth_gradient_contDiff (hf s)).contDiffAt : ContDiffAt ℝ ∞ _ _)
    have hC:ContinuousAt (fun q:V=>‖covariantCoordinates (covariantDerivative (gradient (f s)) q)‖) q:=
      (continuousAt_covariantCoordinates_local hR).norm
    have he: (fun q:V=>Real.sqrt (tensorNormSquared (covariantDerivative (gradient (f s)) q)))=
        (fun q:V=>‖covariantCoordinates (covariantDerivative (gradient (f s)) q)‖) := by
      funext z
      rw [←covariantCoordinates_norm_sq,Real.sqrt_sq (norm_nonneg _)]
    rw [←he] at hC
    exact (hC.add hR.continuousAt.norm).continuousWithinAt
  let F₀:=fun s=> (unitSphere n).piecewise (T s) 0
  have hF₀(s:Bool):Measurable (F₀ s):=(hT s).measurable_piecewise continuousOn_const (isCompact_unitSphere n).measurableSet
  let F:V→ℝ≥0∞:=fun q=>ENNReal.ofReal (glueSphereRegions M c F₀ q)
  have hF:Measurable F:=
    ((hF₀ false).piecewise (hc.region_measurable hM false) (hF₀ true)).ennreal_ofReal
  obtain ⟨N,hN,hNE⟩:=exists_measurable_outwardSphereNormal hM hc
  let β:V→ℝ:=fun q=>⟪gradient (f false) q,N q⟫_ℝ+⟪gradient (f true) q,-N q⟫_ℝ
  have hg₀:Measurable (gradient (f false)):=(smooth_gradient_contDiff (hf false)).continuous.measurable
  have hg₁:Measurable (gradient (f true)):=(smooth_gradient_contDiff (hf true)).continuous.measurable
  have hβ:Measurable β:=(hg₀.inner hN).add (hg₁.inner hN.neg)
  have hβE(q:V)(hq:q∈M):β q=b q:=by
    rw [hCharge hq]
    simp [β,hNE hq,sphereTraceCharge,inner_gradient_left]
  let Θ:=fun (y z:V)=>‖rootWedgeTangential (N y) (directSphereTransport z y (N z))‖
  have hTransport:Measurable (fun p:V×V=>directSphereTransport p.2 p.1 (N p.2)):=
    (directSphereTransport_joint_measurable (n:=n)).comp
      (measurable_snd.prodMk (measurable_fst.prodMk (hN.comp measurable_snd)))
  have hΘ:Measurable (Function.uncurry Θ):=by
    exact projectedRegular_wedge_norm_measurable (fun p:V×V=>N p.1)
      (fun p:V×V=>directSphereTransport p.2 p.1 (N p.2)) (hN.comp measurable_fst) hTransport
  let A:=fun (y z:V)=>ENNReal.ofReal (|β z| *(Θ y z+2*dist z y))
  have hA:Measurable (Function.uncurry A):=
    ((by simpa only [Real.norm_eq_abs,Function.comp_apply] using (hβ.comp measurable_snd).norm : Measurable (fun p:V×V=>|β p.2|)).mul
      (hΘ.add (measurable_const.mul (measurable_snd.dist measurable_fst)))).ennreal_ofReal
  refine ⟨g,F,A,hg,hF,hA,fun _ _=>rfl,?_,?_⟩
  · intro z hz
    unfold F projectedRegular_bulkSize
    by_cases hSide:z∈region M c false <;> simp [glueSphereRegions,F₀,hSide,hz.1,T]
  · intro y hy z hz
    simp [A,Θ,projectedRegular_jumpSize,projectedRegular_angle,hβE z hz,hNE hy,hNE hz]

end YauGap.Rotation
