module
public import YauGap.Limit.ActualPoissonH1Weak
public import YauGap.Limit.ActualPoissonCanonicalTensorWeakNormalized
public import YauGap.Rotation.IncrementWeakExteriorNormalized

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent

namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V
local notation "m" => sphericalSurfaceMeasure M

def actualPoissonH1BN (hM:Hypersurface M)(B:graphClosure hM):Lp ℝ 2 m:=
  normalizedSurfaceL2 hM B.val.fst

/-- True normalized Hessian jump identity for every actual H¹ surface
charge, with the canonical p,T obtained by strong approximants. -/
theorem actualPoissonH1_weak_hessian_normalized
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    (B:graphClosure hM){H:V→V→L[ℝ]V}(hH:ContDiff ℝ ∞ H)
    (hTan:∀ q,‖q‖=1→∀u,⟪q,H q u⟫_ℝ=0):
    let b:=actualPoissonH1BN hM B
    let T:=actualPoissonH1TN hM hc hn B
    let p:=actualPoissonH1PN hM B;
    (∫ x:S,b x*⟪outwardSphereNormal M c x,H x (outwardSphereNormal M c x)⟫_ℝ∂m)=
      (∫ x:S,⟪T x,covariantCoordinates (H x)⟫_ℝ∂ρ)+
      ∫ x:S,⟪p x,poissonFullTensorDiv H x⟫_ℝ∂ρ:=by
  letI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
  obtain ⟨b,hb,hv,hJ⟩:=actualH1_approximation hM B
  obtain ⟨hT,hP,_⟩:=actualPoissonH1_fields_tendsto hM hc hn B hb hv hJ
  obtain ⟨N,hN,_,hTrace⟩:=exists_smooth_tangent_outwardSphereNormal hM hc
  let ψ(x:S):ℝ:=⟪N x,H x (N x)⟫_ℝ
  let E(x:S):CovariantTensor n:=covariantCoordinates (H x)
  let D(x:S):V:=poissonFullTensorDiv H x
  have hψ:Continuous ψ:=(hN.continuous.comp continuous_subtypeVal).inner
    ((hH.continuous.comp continuous_subtypeVal).clm_apply (hN.continuous.comp continuous_subtypeVal))
  have hE:Continuous E:=(covariantCoordinates_continuous.comp hH.continuous).comp continuous_subtypeVal
  have hD:Continuous D:= (show ContinuousOn (poissonFullTensorDiv H) (sphere (0:V) 1) from
    fun q hq=>(poissonFullTensorDiv_continuousAt (mem_sphere_zero_iff_norm.mp hq) hH).continuousWithinAt).restrict
  have hbN:Tendsto (fun j=>normalizedSurfaceL2 hM (surfaceL2 hM (b j) (hb j).continuous)) atTop
      (𝓝 (actualPoissonH1BN hM B)):=((normalizedSurfaceL2_continuous hM).tendsto _).comp hv
  have hL:=actualL2_mapped_pair_tendsto (ContinuousLinearMap.id ℝ ℝ)
    (actual_normalized_test_memLp hψ) hbN
  have hR1:=actualL2_mapped_pair_tendsto (ContinuousLinearMap.id ℝ (CovariantTensor n))
    (actual_normalized_test_memLp hE) hT
  have hR2:=actualL2_mapped_pair_tendsto (ContinuousLinearMap.id ℝ V)
    (actual_normalized_test_memLp hD) hP
  have hEq(j:ℕ):
      (∫x:S,⟪(ContinuousLinearMap.id ℝ ℝ) (normalizedSurfaceL2 hM (surfaceL2 hM (b j) (hb j).continuous) x),ψ x⟫_ℝ∂m)=
      (∫x:S,⟪(ContinuousLinearMap.id ℝ (CovariantTensor n)) (actualCanonicalTensorN hM hc hn (b j) (hb j) x),E x⟫_ℝ∂ρ)+
      ∫x:S,⟪(ContinuousLinearMap.id ℝ V) (actualCanonicalPN hM (b j) (hb j) x),D x⟫_ℝ∂ρ:=by
    have hL':(∫x:S,⟪(ContinuousLinearMap.id ℝ ℝ) (normalizedSurfaceL2 hM (surfaceL2 hM (b j) (hb j).continuous) x),ψ x⟫_ℝ∂m)=
      ∫x:S,⟪covariantCoordinates (physicalSurfaceTensor M c (b j) x),covariantCoordinates (H x)⟫_ℝ∂m:=by
      apply integral_congr_ae
      filter_upwards [sphericalSurfaceMeasure_ae hM,normalizedSurfaceL2_ae hM (surfaceL2 hM (b j) (hb j).continuous),
        normalizedPullback_transfer measurable_subtypeVal (sphericalSurfaceMeasure_map hM)
          (surfaceL2_ae hM (b j) (hb j).continuous)] with x hx he hv'
      change ⟪normalizedSurfaceL2 hM (surfaceL2 hM (b j) (hb j).continuous) x,ψ x⟫_ℝ=_
      rw [he]
      change surfaceL2 hM (b j) (hb j).continuous x=b j x at hv'
      rw [hv',Real.inner_apply]
      unfold physicalSurfaceTensor physicalSurfaceNormal
      rw [if_pos hx,covariantCoordinates_charge_rankOne_pair]
      dsimp [ψ]
      rw [hTrace hx]
    rw [hL']
    exact actualCanonicalPoissonT_weak_normalized hM hc hn (hb j) hH hTan
  have h:=tendsto_nhds_unique hL ((hR1.add hR2).congr' (Eventually.of_forall fun j=>(hEq j).symm))
  have hL0:(∫x:S,⟪(ContinuousLinearMap.id ℝ ℝ) (actualPoissonH1BN hM B x),ψ x⟫_ℝ∂m)=
    ∫x:S,actualPoissonH1BN hM B x*⟪outwardSphereNormal M c x,H x (outwardSphereNormal M c x)⟫_ℝ∂m:=by
    apply integral_congr_ae
    filter_upwards [sphericalSurfaceMeasure_ae hM] with x hx
    change ⟪actualPoissonH1BN hM B x,ψ x⟫_ℝ=_
    rw [Real.inner_apply]
    dsimp [ψ];rw [hTrace hx]
  change (∫x:S,⟪(ContinuousLinearMap.id ℝ ℝ) (actualPoissonH1BN hM B x),ψ x⟫_ℝ∂m)=
    (∫x:S,⟪actualPoissonH1TN hM hc hn B x,E x⟫_ℝ∂ρ)+
    ∫x:S,⟪actualPoissonH1PN hM B x,D x⟫_ℝ∂ρ at h
  rwa [hL0] at h

end YauGap.Limit
