module
public import YauGap.Rotation.ProfileTangentialDualNormalScaleBound
public import YauGap.Rotation.RootWedgeTangentBorel

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace Classical
namespace YauGap.Rotation
open Geometry Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n
set_option maxHeartbeats 1500000

theorem profileNormalPhysical_measurable {M:Set V}(hM:Hypersurface M)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    (weight t:ℝ)(k:ℝ→ℝ){G:V→ℝ}(hG:Measurable G):
    Measurable (profileNormalPhysical M c weight t k G):=by
  let N:=rootWedgeNormalExt M c
  let L(y x:V):V:=wedgeNormalCoefficient weight t k y x (N x)•
    surfaceTangent M y (directSphereTransport x y (N x))
  have hN:=root_wedge_normalExt_measurable hM hc
  have hR:=root_wedge_source_radial_measurable (n:=n) weight t k
  have hC:Measurable (fun p:V×V=>wedgeNormalCoefficient weight t k p.1 p.2 (N p.2)):=by
    have he:(fun p:V×V=>wedgeNormalCoefficient weight t k p.1 p.2 (N p.2))=
      fun p:V×V=> -⟪N p.2,rootWedgeSourceRadial weight t k p.1 p.2⟫_ℝ:=by
      funext p
      unfold wedgeNormalCoefficient wedgeNormalAngle rootWedgeSourceRadial
      rw [real_inner_smul_right];ring
    rw [he]
    exact ((hN.comp measurable_snd).inner hR).neg
  have hT:Measurable (fun p:V×V=>directSphereTransport p.2 p.1 (N p.2)):=by
    have hCoef:Measurable (fun p:V×V=>⟪p.1,N p.2⟫_ℝ/(1+⟪p.1,p.2⟫_ℝ)):=
      (measurable_fst.inner (hN.comp measurable_snd)).div (measurable_const.add (measurable_fst.inner measurable_snd))
    unfold directSphereTransport
    exact (hN.comp measurable_snd).sub (hCoef.smul (measurable_fst.add measurable_snd))
  have hP:Measurable (fun p:V×V=>surfaceTangent M p.1 (directSphereTransport p.2 p.1 (N p.2))):=
    (surfaceTangent_joint_measurable_projDist hM).comp (measurable_fst.prodMk hT)
  have hL:Measurable (Function.uncurry L):=hC.smul hP
  have hMe:Measurable (fun p:V×V=>G p.2•L p.1 p.2):=(hG.comp measurable_snd).smul hL
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  convert (hMe.stronglyMeasurable.integral_prod_right' (ν:=surfaceMeasure M)).measurable using 1
  funext y
  unfold profileNormalPhysical
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with x hx
  have he:N x=outwardSphereNormal M c x:=root_wedge_normalExt_eq hx
  simp [L,he,surfaceKernelNormalLimit]

theorem profileNormalList_real_of_lintegral {M O:Set V}(hM:Hypersurface M)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    (weight t d:ℝ)(k:ℝ→ℝ){ι:Type}(J:Finset ι)(G:ι→V→ℝ)(hG:∀m,Measurable (G m))
    {B:ℝ}(hB:0≤B)
    (hb:(∫⁻ y,ENNReal.ofReal (∑m∈J,‖d•profileNormalPhysical M c weight t k (G m) y‖^2)
      ∂(ENNReal.ofReal d•surfaceMeasure M).restrict O)≤ENNReal.ofReal B):
    (∀m∈J,Integrable (fun y=>‖d•profileNormalPhysical M c weight t k (G m) y‖^2)
      ((ENNReal.ofReal d•surfaceMeasure M).restrict O))∧
    (∑m∈J,∫ y,‖d•profileNormalPhysical M c weight t k (G m) y‖^2
      ∂(ENNReal.ofReal d•surfaceMeasure M).restrict O)≤B:=by
  let μ:Measure V:=(ENNReal.ofReal d•surfaceMeasure M).restrict O
  let f(m:ι)(y:V):ℝ:=‖d•profileNormalPhysical M c weight t k (G m) y‖^2
  change (∫⁻ y,ENNReal.ofReal (∑m∈J,f m y)∂μ)≤ENNReal.ofReal B at hb
  have hfn(m:ι)(y:V):0≤f m y:=sq_nonneg _
  have hf (m:ι):Measurable (f m):=by
    have h:Measurable (fun x:V=>d•profileNormalPhysical M c weight t k (G m) x):=
      (measurable_const (a:=d)).smul (profileNormalPhysical_measurable hM hc weight t k (hG m))
    exact h.norm.pow_const 2
  have hInt(m:ι)(hm:m∈J):Integrable (f m) μ:=by
    refine ⟨(hf m).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have he(y:V):‖f m y‖=f m y:=Real.norm_of_nonneg (hfn m y)
    simp_rw [he]
    have hpt (y:V):f m y≤∑j∈J,f j y:=Finset.single_le_sum (fun j _=>hfn j y) hm
    have hh:(∫⁻ y,ENNReal.ofReal (f m y)∂μ)≤∫⁻ y,ENNReal.ofReal (∑j∈J,f j y)∂μ:=
      lintegral_mono (fun y=>ENNReal.ofReal_le_ofReal (hpt y))
    exact hh.trans_lt (hb.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hInt,?_⟩
  change (∑m∈J,∫y,f m y∂μ)≤B
  rw [←integral_finsetSum _ hInt]
  have hSi:Integrable (fun y=>∑m∈J,f m y) μ:=integrable_finsetSum J hInt
  have hSnn:∀ᵐ y∂μ,0≤∑m∈J,f m y:=ae_of_all _ fun y=>Finset.sum_nonneg fun m _=>hfn m y
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp ((ofReal_integral_eq_lintegral_ofReal hSi hSnn).trans_le hb)
end YauGap.Rotation
