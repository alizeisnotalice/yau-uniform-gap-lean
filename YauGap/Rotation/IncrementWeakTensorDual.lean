module
public import YauGap.Rotation.IncrementWeakPoissonScale
public import YauGap.Rotation.IncrementWeakExteriorReceivers

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace MeasureTheory ENNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Limit
namespace YauGap.Rotation
variable {n:ℕ}{M:Set (LocalAmbient n)}{c:Round n→Bool}
local notation "V" => LocalAmbient n

theorem increment_local_load_test (hM:Hypersurface M)(G:Lp ℝ 2 (surfaceMeasure M))
    {P:Set V}(hP:MeasurableSet P)(hs:∀ᵐ q∂surfaceMeasure M,q∉P→G q=0)
    {Z:V→ℝ}(hZ:MemLp Z 2 (surfaceMeasure M)):
    ‖∫q,G q*Z q∂surfaceMeasure M‖≤‖G‖*Real.sqrt (∫q in P,Z q^2∂surfaceMeasure M):=by
  have hG:MemLp (G:V→ℝ) 2 (surfaceMeasure M):=Lp.memLp G
  have hR:(∫q,G q*Z q∂surfaceMeasure M)=∫q in P,G q*Z q∂surfaceMeasure M:=by
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hs] with q hq hqP
    rw [hq hqP,zero_mul]
  have hGN:∫q,G q^2∂surfaceMeasure M=‖G‖^2:=by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    exact ae_of_all _ fun q=>by simp [pow_two]
  have hGpart:(∫q in P,G q^2∂surfaceMeasure M)≤‖G‖^2:=by
    rw [←hGN]
    exact setIntegral_le_integral hG.integrable_sq (Eventually.of_forall fun q=>sq_nonneg _)
  rw [hR]
  calc
    _≤Real.sqrt (∫q in P,G q^2∂surfaceMeasure M)*Real.sqrt (∫q in P,Z q^2∂surfaceMeasure M):=
      increment_integral_mul_Cauchy (hG.mono_measure Measure.restrict_le_self) (hZ.mono_measure Measure.restrict_le_self)
    _≤_:=by
      rw [←Real.sqrt_sq (norm_nonneg G)]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hGpart) (Real.sqrt_nonneg _)

/-- True regular Hessian weak norm bounded by the actual normal tensor trace
and the actual spherical derivative test. No estimate of bulk H² norm of
the Poisson potential is used. -/
theorem increment_tensor_dual_bound (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {b:V→ℝ}(hb:ContDiff ℝ ∞ b){P:Set V}(hP:MeasurableSet P)
    (hs:∀ᵐ q∂surfaceMeasure M,q∉P→b q=0)
    {H:V→V→L[ℝ]V}(hH:ContDiff ℝ ∞ H)(hTan:∀q,‖q‖=1→∀u,⟪q,H q u⟫_ℝ=0):
    let T:=actualCanonicalPoissonT hM hc hn b hb
    let G:=surfaceL2 hM b hb.continuous
    let p:=sphereGradientVolume n (spherePoissonJet hM G)
    let D:=poissonFullTensorDiv H
    let N:=fun q=>⟪outwardSphereNormal M c q,H q (outwardSphereNormal M c q)⟫_ℝ
    ‖∫q,⟪T q,covariantCoordinates (H q)⟫_ℝ∂sphereVolume n‖≤
      ‖G‖*Real.sqrt (∫q in P,N q^2∂surfaceMeasure M)+
      ‖p‖*Real.sqrt (∫q,‖D q‖^2∂sphereVolume n):=by
  let T:=actualCanonicalPoissonT hM hc hn b hb
  let G:=surfaceL2 hM b hb.continuous
  let p:=sphereGradientVolume n (spherePoissonJet hM G)
  let D:=poissonFullTensorDiv H
  let N:=fun q=>⟪outwardSphereNormal M c q,H q (outwardSphereNormal M c q)⟫_ℝ
  have hN:=actual_normalTensor_test_memLp hM hc hH
  have hD:MemLp D 2 (sphereVolume n):=sphere_memLp_of_continuousOn (fun q hq=>
    (poissonFullTensorDiv_continuousAt (mem_sphere_zero_iff_norm.mp hq) hH).continuousWithinAt)
  have hWeak:=actualCanonicalPoissonT_weak hM hc hn hb hH hTan
  have hSupp:∀ᵐ q∂surfaceMeasure M,q∉P→G q=0:=by
    filter_upwards [surfaceL2_ae hM b hb.continuous,hs] with q he hq hnq
    change G q=b q at he
    rw [he,hq hnq]
  have hLoad:=increment_local_load_test hM G hP hSupp hN
  have hGb:(∫q,G q*N q∂surfaceMeasure M)=∫q,b q*N q∂surfaceMeasure M:=by
    apply integral_congr_ae
    filter_upwards [surfaceL2_ae hM b hb.continuous] with q hq
    change G q=b q at hq
    rw [hq]
  rw [hGb] at hLoad
  have hPair: (∫q,⟪p q,D q⟫_ℝ∂sphereVolume n)=⟪p,hD.toLp D⟫_ℝ:=by
    symm
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hD.coeFn_toLp] with q hq
    rw [hq]
  have hDnorm:‖hD.toLp D‖^2=∫q,‖D q‖^2∂sphereVolume n:=by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hD.coeFn_toLp] with q hq
    rw [hq,real_inner_self_eq_norm_sq]
  have hpD:‖∫q,⟪p q,D q⟫_ℝ∂sphereVolume n‖≤‖p‖*Real.sqrt (∫q,‖D q‖^2∂sphereVolume n):=by
    rw [hPair,←hDnorm,Real.sqrt_sq (norm_nonneg _),Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  change (∫q,b q*N q∂surfaceMeasure M)=(∫q,⟪T q,covariantCoordinates (H q)⟫_ℝ∂sphereVolume n)+
    ∫q,⟪p q,D q⟫_ℝ∂sphereVolume n at hWeak
  change ‖∫q,⟪T q,covariantCoordinates (H q)⟫_ℝ∂sphereVolume n‖≤_
  rw [eq_sub_of_add_eq hWeak.symm]
  exact (norm_sub_le _ _).trans (add_le_add hLoad hpD)

end YauGap.Rotation
