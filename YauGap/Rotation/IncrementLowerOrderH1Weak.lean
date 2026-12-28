module
public import YauGap.Rotation.IncrementLowerOrderPairAlgebra
public import YauGap.Limit.ActualPoissonH1Hessian

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Resolvent
open scoped Topology ContDiff InnerProductSpace BigOperators
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V
local notation "W" => Measure.real (roundVolume n) univ
set_option maxHeartbeats 2000000

theorem increment_normalizedVolume_pair {F:Type*}[NormedAddCommGroup F][InnerProductSpace ℝ F]
    (T:Lp F 2 (sphereVolume n)){H:V→F}(hH:AEStronglyMeasurable H (sphereVolume n)):
    (∫q:S,⟪normalizedVolumeL2 T q,H q⟫_ℝ∂ρ)=W⁻¹*(∫q,⟪T q,H q⟫_ℝ∂sphereVolume n):=by
  calc
    _=∫q:S,⟪T q,H q⟫_ℝ∂ρ:=by
      apply integral_congr_ae
      filter_upwards [normalizedVolumeL2_ae T] with q hq
      rw [hq]
    _=_:=integral_sphericalProbability_ambient_ae _ ((Lp.aestronglyMeasurable T).inner hH)

theorem increment_normalizedSurface_pair {M:Set V}(hM:Hypersurface M)
    (G:Lp ℝ 2 (surfaceMeasure M)){N:V→ℝ}(hN:AEStronglyMeasurable N (surfaceMeasure M)):
    (∫q:S,normalizedSurfaceL2 hM G q*N q∂sphericalSurfaceMeasure M)=
      W⁻¹*(∫q,G q*N q∂surfaceMeasure M):=by
  calc
    _=∫q:S,G q*N q∂sphericalSurfaceMeasure M:=by
      apply integral_congr_ae
      filter_upwards [normalizedSurfaceL2_ae hM G] with q hq
      rw [hq]
    _=_:=integral_sphericalSurfaceMeasure_ae hM _ ((Lp.aestronglyMeasurable G).mul hN)

theorem increment_H1_physical_weak_hessian {M:Set V}{c:Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:Separation.GlobalSides (Separation.wall M) c)(hn:0<n)
    (A:graphClosure hM){H:V→V→L[ℝ]V}(hH:ContDiff ℝ ∞ H)
    (hTan:∀q,‖q‖=1→∀u,⟪q,H q u⟫_ℝ=0):
    let G:=A.val.fst
    let T:=actualPoissonH1T hM hc hn A
    let p:=sphereGradientVolume n (spherePoissonJet hM G)
    let N:=fun q=>⟪outwardSphereNormal M c q,H q (outwardSphereNormal M c q)⟫_ℝ
    (∫q,G q*N q∂surfaceMeasure M)=(∫q,⟪T q,covariantCoordinates (H q)⟫_ℝ∂sphereVolume n)+
      ∫q,⟪p q,poissonFullTensorDiv H q⟫_ℝ∂sphereVolume n:=by
  dsimp only
  let G:=A.val.fst
  let T:=actualPoissonH1T hM hc hn A
  let p:=sphereGradientVolume n (spherePoissonJet hM G)
  let N:=fun q=>⟪outwardSphereNormal M c q,H q (outwardSphereNormal M c q)⟫_ℝ
  let D:=poissonFullTensorDiv H
  have hN:=actual_normalTensor_test_memLp hM hc hH
  have hD:MemLp D 2 (sphereVolume n):=sphere_memLp_of_continuousOn (fun q hq=>
    (poissonFullTensorDiv_continuousAt (mem_sphere_zero_iff_norm.mp hq) hH).continuousWithinAt)
  have hWeak:=actualPoissonH1_weak_hessian_normalized hM hc hn A hH hTan
  change (∫q:S,normalizedSurfaceL2 hM G q*N q∂sphericalSurfaceMeasure M)=
      (∫q:S,⟪normalizedVolumeL2 T q,covariantCoordinates (H q)⟫_ℝ∂ρ)+
      ∫q:S,⟪normalizedVolumeL2 p q,D q⟫_ℝ∂ρ at hWeak
  rw [increment_normalizedSurface_pair hM G hN.aestronglyMeasurable,
    increment_normalizedVolume_pair (H:=fun q=>covariantCoordinates (H q)) T
      (covariantCoordinates_continuous.comp hH.continuous).aestronglyMeasurable,
    increment_normalizedVolume_pair p hD.aestronglyMeasurable,←mul_add] at hWeak
  exact mul_left_cancel₀ (inv_ne_zero (roundVolume_mass_pos n).ne') hWeak

/-- Actual H1 charge weak bound with support only in the genuine L²
trace. No approximation support hypothesis or ambient-a.e. loophole. -/
theorem increment_H1_tensor_dual_bound {M:Set V}{c:Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:Separation.GlobalSides (Separation.wall M) c)(hn:0<n)
    (A:graphClosure hM){P:Set V}(hP:MeasurableSet P)
    (hs:∀ᵐ q∂surfaceMeasure M,q∉P→A.val.fst q=0)
    {H:V→V→L[ℝ]V}(hH:ContDiff ℝ ∞ H)(hTan:∀q,‖q‖=1→∀u,⟪q,H q u⟫_ℝ=0):
    let G:=A.val.fst
    let T:=actualPoissonH1T hM hc hn A
    let p:=sphereGradientVolume n (spherePoissonJet hM G)
    let D:=poissonFullTensorDiv H
    let N:=fun q=>⟪outwardSphereNormal M c q,H q (outwardSphereNormal M c q)⟫_ℝ
    ‖∫q,⟪T q,covariantCoordinates (H q)⟫_ℝ∂sphereVolume n‖≤
      ‖G‖*Real.sqrt (∫q in P,N q^2∂surfaceMeasure M)+
      ‖p‖*Real.sqrt (∫q,‖D q‖^2∂sphereVolume n):=by
  dsimp only
  let G:=A.val.fst
  let T:=actualPoissonH1T hM hc hn A
  let p:=sphereGradientVolume n (spherePoissonJet hM G)
  let D:=poissonFullTensorDiv H
  let N:=fun q=>⟪outwardSphereNormal M c q,H q (outwardSphereNormal M c q)⟫_ℝ
  have hN:=actual_normalTensor_test_memLp hM hc hH
  have hD:MemLp D 2 (sphereVolume n):=sphere_memLp_of_continuousOn (fun q hq=>
    (poissonFullTensorDiv_continuousAt (mem_sphere_zero_iff_norm.mp hq) hH).continuousWithinAt)
  have hWeak:=increment_H1_physical_weak_hessian hM hc hn A hH hTan
  have hLoad:=increment_local_load_test hM G hP hs hN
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
  change (∫q,G q*N q∂surfaceMeasure M)=(∫q,⟪T q,covariantCoordinates (H q)⟫_ℝ∂sphereVolume n)+
    ∫q,⟪p q,D q⟫_ℝ∂sphereVolume n at hWeak
  change ‖∫q,⟪T q,covariantCoordinates (H q)⟫_ℝ∂sphereVolume n‖≤_
  rw [eq_sub_of_add_eq hWeak.symm]
  exact (norm_sub_le _ _).trans (add_le_add hLoad hpD)

end YauGap.Rotation
