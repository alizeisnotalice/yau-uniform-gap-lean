module
public import YauGap.Limit.ActualSamplingFrameFamily
public import YauGap.Hodge.ActualProductTestWedgeContinuous
public import YauGap.Sampling.ActualSpatialCutoffKernelGradient
public import YauGap.Sampling.ActualSpatialCutoffErrorFubini

@[expose] public noncomputable section
open Finset MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling
namespace YauGap.Limit
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "W" => Measure.real (roundVolume n) univ
local notation "vol" => sphereVolume n

/-- Exact projected gradient of the compact kernel on every physical
off-diagonal pair, including the zero branch beyond its angular support. -/
theorem actualSampling_kernel_gradient
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {x y:V}(hx:‖x‖=1)(hy:‖y‖=1)(hne:y≠x):
    roundGradient (wedgeActualGreen weight t k y) x=
      actualSpatialGradientKernel (radialCompactGreen n weight t k) t y x:=by
  let l:=actualSpatialAngle y x
  let K:=radialCompactGreen n weight t k
  have hl:0<l:=Real.arccos_pos.mpr (wedge_inner_lt_one_of_off hy hx hne)
  by_cases h:l<t
  · have hd:=wedge_radialDerivative_positive hw ht htπ hI hl
    exact actualSpatialGradientKernel_exact_inner K t hx hy htπ ⟨hl,h⟩ hd.differentiableAt
  · rw [wedgeActualGreen_gradient_direction hw ht htπ hI hy hx hne]
    change deriv K l • _=_
    rw [wedge_radialGreen_derivative_outer n hw ht htπ hI (le_of_not_gt h),zero_smul]
    unfold actualSpatialGradientKernel
    exact (if_neg (fun hp=>h hp.2)).symm

set_option maxHeartbeats 2500000
/-- Literal differentiated actual compact kernel against a sphere
Lipschitz source, at every off-wall physical output. The continuous
extension is used only to derive the derivative of the same kernel;
the original source agrees pointwise on the wall. -/
theorem actualSampling_radial_kernel {M:Set V}(hM:Hypersurface M)
    {weight t:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {G:V→ℝ}{L:ℝ≥0}(hG:LipschitzOnWith L G (unitSphere n))
    {x:V}(hx:‖x‖=1)(hxM:x∉M):
    DifferentiableAt ℝ (radialExtension (wedgeActualPotential M weight t k G)) x ∧
    gradient (radialExtension (wedgeActualPotential M weight t k G)) x=
      ∫y,G y•actualSpatialGradientKernel (radialCompactGreen n weight t k) t y x∂surfaceMeasure M:=by
  obtain ⟨g,hg,he⟩:=hG.extend_real
  let P:=wedgeActualPotential M weight t k G
  let Q:=wedgeActualPotential M weight t k g
  have hE:P=Q:=by
    funext z
    unfold P Q wedgeActualPotential
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    rw [he (hM.2.2.1 y hy)]
  rw [show wedgeActualPotential M weight t k G=P from rfl,hE]
  obtain ⟨j,hj⟩:=(actualProduct_regularized_eventuallyEq hM (weight:=weight) (t:=t) (k:=k) g hx hxM).exists
  have hD: DifferentiableAt ℝ Q x:=
    ((actualProduct_regularized_continuous_charge hM hw ht htπ hI hg.continuous j).1.differentiable_one x).congr_of_eventuallyEq hj.symm
  have hx0:x≠0:=by intro h;rw [h] at hx;norm_num at hx
  have hD':DifferentiableAt ℝ Q (radialRetraction x):=by rwa [radialRetraction_eq_self_of_norm_eq_one hx]
  refine ⟨hD'.comp x ((contDiffAt_radialRetraction (k:=1) hx0).differentiableAt (by simp)),?_⟩
  rw [gradient_radialExtension_eq_sphereProjectedGradient hx hD]
  change roundGradient Q x=_
  rw [(actualProduct_wedge_continuous_gradient hM hw ht htπ hI hg.continuous hx hxM).2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
  rw [←he (hM.2.2.1 y hy),actualSampling_kernel_gradient hw ht htπ hI hx (hM.2.2.1 y hy)
    (fun e=>hxM (e ▸ hy))]

namespace ActualSamplingFixedFamily

/-- Exact physical normalization of σ∇a as the differentiated Green
kernel action against the actual scaled surface measure. -/
theorem volume_coefficient_kernel (F:ActualSamplingFixedFamily n)(i:ℕ)(j:F.Index i):
    ∀ᵐ x∂vol,F.Q.σ i•gradient (radialExtension (F.coefficient i j)) x=
      -(1/W)•actualSpatialKernelAction (F.Q.area i) (F.χ i j.1) (fun y=>F.φ j.2 (F.Q.f i y))
        (fun p:V×V=>actualSpatialGradientKernel
          (radialCompactGreen n (sphericalRadialAreaRatio V n) (F.b*F.r i j.1)
            (shortHaarKernel F.μ F.ν F.w (F.b*F.r i j.1))) (F.b*F.r i j.1) p.1 p.2) x:=by
  let t:=F.b*F.r i j.1
  let k:=shortHaarKernel F.μ F.ν F.w t
  let weight:=sphericalRadialAreaRatio V n
  let K(p:V×V):V:=actualSpatialGradientKernel (radialCompactGreen n weight t k) t p.1 p.2
  let G:=F.charge i j
  have hS:∀ᵐ x∂vol,‖x‖=1:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hOff:∀ᵐ x∂vol,x∉F.Q.M i:=ae_iff.2 (by simpa only [not_not,ofPred_mem_eq] using sphereVolume_interface_null (F.Q.hM i))
  have ht:0<t:=mul_pos F.hb (F.hr i _ j.1.property).1
  have K:=F.kernel i _ j.1.property
  obtain ⟨L,hL⟩:=F.charge_lipschitz i j
  filter_upwards [hS,hOff] with x hx hxM
  have h:=actualSampling_radial_kernel (F.Q.hM i) (sphericalRadialAreaRatio_pos n) ht K.t_pi K.radial_integrable hL hx hxM
  have he:F.coefficient i j=(fun y=>-(F.Q.κ i/(F.Q.σ i*W))*wedgeActualPotential (F.Q.M i) weight t k G y+0):=by
    funext y
    simp only [coefficient,actualSamplingCompactCoefficient,add_zero]
    rfl
  rw [he,actualProduct_gradient_affine _ _ _ h.1,h.2,smul_smul]
  change (F.Q.σ i*-(F.Q.κ i/(F.Q.σ i*W)))•(∫y,G y•K (y,x)∂surfaceMeasure (F.Q.M i))=
      -(1/W)•(∫y,G y•K (y,x)∂F.Q.area i)
  rw [PhysicalNormalSequence.area,integral_smul_measure,ENNReal.toReal_ofReal (F.Q.hκ i),smul_smul]
  congr 1
  have hW:0<W:=roundVolume_mass_pos n
  field_simp [(F.Q.hσ i).ne',hW.ne']
  <;> ring
end ActualSamplingFixedFamily
end YauGap.Limit
