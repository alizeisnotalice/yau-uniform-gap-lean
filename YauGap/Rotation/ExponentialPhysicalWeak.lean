module
public import YauGap.Rotation.ExponentialPhysicalFields
public import YauGap.Rotation.ExponentialRankPairing
public import YauGap.Hodge.PoissonFullTensorIntegrable
public import YauGap.Hodge.WeakConstantGradientCharge

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V
local notation "W" => Measure.real (roundVolume n) univ
local notation "vol" => YauGap.Harmonic.sphereVolume n

theorem sphericalProbability_map_ambient :
    Measure.map (Subtype.val:S→V) ρ=(roundVolume n univ)⁻¹ • vol:=by
  rw [sphericalProbability_eq_roundProbability_all,roundProbability,Measure.map_smul, map_roundVolume]
  exact measurable_subtypeVal.aemeasurable

theorem integral_sphericalProbability_ambient_ae (f:V→ℝ)(hf:AEStronglyMeasurable f vol):
    (∫ x:S,f x∂ρ)=W⁻¹*(∫ x,f x∂vol):=by
  have hf':AEStronglyMeasurable f (Measure.map (Subtype.val:S→V) ρ):=by
    rw [sphericalProbability_map_ambient]
    exact hf.smul_measure _
  have H:=integral_map (μ:=ρ) measurable_subtypeVal.aemeasurable hf'
  rw [sphericalProbability_map_ambient,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul] at H
  exact H.symm

theorem integral_sphericalSurfaceMeasure_ae {M:Set V}(hM:Hypersurface M)(f:V→ℝ)
    (hf:AEStronglyMeasurable f (surfaceMeasure M)):
    (∫ x:S,f x∂sphericalSurfaceMeasure M)=W⁻¹*(∫x,f x∂surfaceMeasure M):=by
  have hf':AEStronglyMeasurable f (Measure.map (Subtype.val:S→V) (sphericalSurfaceMeasure M)):=by
    rw [sphericalSurfaceMeasure_map hM]
    exact hf.smul_measure _
  have H:=integral_map (μ:=sphericalSurfaceMeasure M) measurable_subtypeVal.aemeasurable hf'
  rw [sphericalSurfaceMeasure_map hM,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul] at H
  exact H.symm

def physicalSurfaceTensor (M:Set V)(c:YauGap.Separation.Round n→Bool)(b:V→ℝ)(x:S):B:=
  b x • InnerProductSpace.rankOne ℝ (physicalSurfaceNormal M c x) (physicalSurfaceNormal M c x)

theorem physicalSurfaceTensor_measurable_bounded {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {b:V→ℝ}(hb:Continuous b):
    Measurable (physicalSurfaceTensor M c b) ∧ ∃ A:ℝ,0≤A∧∀x:S,‖physicalSurfaceTensor M c b x‖≤A:=by
  obtain ⟨hn,hNu⟩:=physicalSurfaceNormal_measurable_unit hM hc
  let L:V→L[ℝ](V→L[ℝ] B):=InnerProductSpace.rankOne ℝ
  have hL:Continuous (fun x:V=>InnerProductSpace.rankOne ℝ x x):=L.continuous.clm_apply continuous_id
  have hm:Measurable (physicalSurfaceTensor M c b):=
    (hb.measurable.comp measurable_subtypeVal).smul (hL.measurable.comp hn)
  obtain ⟨A,hA⟩:=(isCompact_sphere (0:V) 1).bddAbove_image (f:=fun q=>‖b q‖) hb.norm.continuousOn
  refine ⟨hm,max 0 A,le_max_left _ _,?_⟩
  intro x
  rw [physicalSurfaceTensor,norm_smul,InnerProductSpace.norm_rankOne,hNu,one_mul,mul_one]
  exact (hA (mem_image_of_mem _ x.property)).trans (le_max_right _ _)

theorem physicalSurfaceTensor_tangent_ae {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    (b:V→ℝ):
    (∀ᵐ x:S∂sphericalSurfaceMeasure M,physicalSurfaceTensor M c b x (x:V)=0) ∧
      ∀ᵐ x:S∂sphericalSurfaceMeasure M,∀u:V,⟪(x:V),physicalSurfaceTensor M c b x u⟫_ℝ=0:=by
  have h:=sphericalSurfaceMeasure_ae hM
  constructor
  · filter_upwards [h] with x hx
    have hN:⟪outwardSphereNormal M c (x:V),(x:V)⟫_ℝ=0:=
      (real_inner_comm _ _).trans (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (outwardSphereNormal_spec hM hc hx).2.2.1)
    unfold physicalSurfaceTensor physicalSurfaceNormal
    rw [if_pos hx]
    change b x • (⟪outwardSphereNormal M c (x:V),(x:V)⟫_ℝ • outwardSphereNormal M c x)=0
    rw [hN,zero_smul,smul_zero]
  · filter_upwards [h] with x hx
    intro u
    have hN:⟪(x:V),outwardSphereNormal M c (x:V)⟫_ℝ=0:=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (outwardSphereNormal_spec hM hc hx).2.2.1
    unfold physicalSurfaceTensor physicalSurfaceNormal
    rw [if_pos hx]
    change ⟪(x:V),b x • (⟪outwardSphereNormal M c (x:V),u⟫_ℝ • outwardSphereNormal M c x)⟫_ℝ=0
    rw [real_inner_smul_right,real_inner_smul_right,hN,mul_zero,mul_zero]

/-- The actual weak jump in the common normalized sphere/source measure
convention used by the orthogonal Haar kernels. -/
theorem normalized_poisson_weak_tensor {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {f:Bool→V→ℝ}(hf:∀s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q)
    {a b:V→ℝ}(hTrace:∀s,EqOn (f s) a M)(hCharge:EqOn b (sphereTraceCharge M c f) M)
    (hb:ContDiff ℝ ∞ b){H:V→B}(hH:ContDiff ℝ ∞ H)
    (hTan:∀q,‖q‖=1→∀u,⟪q,H q u⟫_ℝ=0):
    (∫ x:S,⟪covariantCoordinates (physicalSurfaceTensor M c b x),covariantCoordinates (H x)⟫_ℝ∂sphericalSurfaceMeasure M)=
      (∫ x:S,⟪covariantCoordinates (poissonTensorField M c f x),covariantCoordinates (H x)⟫_ℝ∂ρ)+
      ∫ x:S,⟪poissonVectorField M c f x,poissonFullTensorDiv H x⟫_ℝ∂ρ:=by
  let F(q:V):ℝ:=b q*⟪outwardSphereNormal M c q,H q (outwardSphereNormal M c q)⟫_ℝ
  let T(q:V):ℝ:=⟪covariantCoordinates (glueSphereRegions M c
    (fun s=>covariantDerivative (gradient (f s))) q),covariantCoordinates (H q)⟫_ℝ
  let P(q:V):ℝ:=⟪glueSphereRegions M c
    (fun s=>radialTangentField (gradient (f s))) q,poissonFullTensorDiv H q⟫_ℝ
  have hF:Integrable F (surfaceMeasure M):=
    surface_integrable_of_continuousOn hM (hb.continuous.continuousOn.mul
      ((continuousOn_outwardSphereNormal hM hc).inner (hH.continuous.continuousOn.clm_apply
        (continuousOn_outwardSphereNormal hM hc))))
  have hi:=poisson_fullTensor_bulk_integrable hM hc hf hH
  have hW:=poisson_fullTensor_weak_jump_separate hM hc hf hTrace hCharge hH hTan
  change (∫ q,F q∂surfaceMeasure M)=(∫q,T q∂vol)+∫q,P q∂vol at hW
  have hLeft:(∫ x:S,⟪covariantCoordinates (physicalSurfaceTensor M c b x),covariantCoordinates (H x)⟫_ℝ∂sphericalSurfaceMeasure M)=
    ∫ x:S,F x∂sphericalSurfaceMeasure M:=by
    apply integral_congr_ae
    filter_upwards [sphericalSurfaceMeasure_ae hM] with x hx
    unfold physicalSurfaceTensor physicalSurfaceNormal F
    rw [if_pos hx,covariantCoordinates_charge_rankOne_pair]
  rw [hLeft,integral_sphericalSurfaceMeasure_ae hM F hF.aestronglyMeasurable]
  change _=(∫x:S,T x∂ρ)+∫x:S,P x∂ρ
  rw [integral_sphericalProbability_ambient_ae T hi.1.aestronglyMeasurable,
    integral_sphericalProbability_ambient_ae P hi.2.aestronglyMeasurable,hW,mul_add]

end YauGap.Rotation
