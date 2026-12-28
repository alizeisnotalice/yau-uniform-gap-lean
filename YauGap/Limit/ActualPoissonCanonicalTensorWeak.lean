module
public import YauGap.Limit.ActualPoissonCanonicalTensor
public import YauGap.Rotation.ExponentialDivSmoothTest

@[expose] public noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation

namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

theorem sphere_memLp_of_continuousOn {H:Type*}[NormedAddCommGroup H][NormedSpace ℝ H]
    {u:V→H}(hu:ContinuousOn u (sphere 0 1)):
    MemLp u 2 (sphereVolume n):=by
  rw [sphereVolume_eq_hausdorff_restrict]
  apply (memLp_two_iff_integrable_sq_norm (hu.aestronglyMeasurable isClosed_sphere.measurableSet)).mpr
  exact (hu.norm.pow 2).integrableOn_of_subset_isCompact (isCompact_sphere _ _)
    isClosed_sphere.measurableSet Subset.rfl measure_unitSphere_ne_top

theorem actual_normalTensor_test_memLp (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {H:V→B}(hH:ContDiff ℝ ∞ H):
    MemLp (fun q=>⟪outwardSphereNormal M c q,H q (outwardSphereNormal M c q)⟫_ℝ) 2 (surfaceMeasure M):=by
  have hN:=continuousOn_outwardSphereNormal hM hc
  have h : ContinuousOn (fun q=>⟪outwardSphereNormal M c q,H q (outwardSphereNormal M c q)⟫_ℝ) M:=hN.inner (hH.continuous.continuousOn.clm_apply hN)
  apply (memLp_two_iff_integrable_sq_norm (h.aestronglyMeasurable hM.1.measurableSet)).mpr
  exact surface_integrable_of_continuousOn hM (h.norm.pow 2)

/-- The canonical L² regular Hessian satisfies the actual weak Hessian jump
against every smooth tangent tensor test, for *arbitrary smooth charges*.
This is the strong-limit extension of the genuine chamber Stokes identity. -/
theorem actualCanonicalPoissonT_weak (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {b:V→ℝ}(hb:ContDiff ℝ ∞ b){H:V→B}(hH:ContDiff ℝ ∞ H)
    (hTan:∀ q,‖q‖=1→∀ u,⟪q,H q u⟫_ℝ=0):
    (∫q,b q*⟪outwardSphereNormal M c q,H q (outwardSphereNormal M c q)⟫_ℝ∂surfaceMeasure M)=
      (∫q,⟪actualCanonicalPoissonT hM hc hn b hb q,covariantCoordinates (H q)⟫_ℝ∂sphereVolume n)+
      ∫q,⟪sphereGradientVolume n (spherePoissonJet hM (surfaceL2 hM b hb.continuous)) q,
        poissonFullTensorDiv H q⟫_ℝ∂sphereVolume n:=by
  let N(q:V):ℝ:=⟪outwardSphereNormal M c q,H q (outwardSphereNormal M c q)⟫_ℝ
  let D:=poissonFullTensorDiv H
  let Kt (q:V):CovariantTensor n:=covariantCoordinates (H q)
  have hN:=actual_normalTensor_test_memLp hM hc hH
  have hD:MemLp D 2 (sphereVolume n):=sphere_memLp_of_continuousOn (fun q hq=>
    (poissonFullTensorDiv_continuousAt (mem_sphere_zero_iff_norm.mp hq) hH).continuousWithinAt)
  have hC:MemLp Kt 2 (sphereVolume n):=sphere_memLp_of_continuousOn
    (covariantCoordinates_continuous.comp hH.continuous).continuousOn
  let Nlp:=hN.toLp N
  let Dlp:=hD.toLp D
  let Clp:=hC.toLp Kt
  obtain ⟨F,hVal,_,hP,hT⟩:=actualCanonicalPoissonT_approx hM hc hn hb
  have hNpair {b':V→ℝ}(hb':ContDiff ℝ ∞ b'):
      ⟪surfaceL2 hM b' hb'.continuous,Nlp⟫_ℝ=∫q,b' q*N q∂surfaceMeasure M:=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [surfaceL2_ae hM b' hb'.continuous,hN.coeFn_toLp] with q hq hNq
    dsimp only [Nlp]
    rw [hq,hNq]
    simp [N,mul_comm]
  have hPpair (p:Lp V 2 (sphereVolume n)):
      ⟪p,Dlp⟫_ℝ=∫q,⟪p q,D q⟫_ℝ∂sphereVolume n:=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hD.coeFn_toLp] with q hq
    dsimp only [Dlp]
    rw [hq]
  have hTpair (T:Lp (CovariantTensor n) 2 (sphereVolume n)):
      ⟪T,Clp⟫_ℝ=∫q,⟪T q,Kt q⟫_ℝ∂sphereVolume n:=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hC.coeFn_toLp] with q hq
    dsimp only [Clp]
    rw [hq]
  have hTest(j:ℕ):⟪(F j).bL2 hM,Nlp⟫_ℝ=⟪(F j).T hM hc,Clp⟫_ℝ+⟪(F j).p hM hc,Dlp⟫_ℝ:=by
    change ⟪surfaceL2 hM (F j).b (F j).hb.continuous,Nlp⟫_ℝ=_
    rw [hNpair (F j).hb,hTpair,hPpair]
    have hTe:(∫q,⟪(F j).T hM hc q,Kt q⟫_ℝ∂sphereVolume n)=∫q,⟪actualChamberT M c (F j).f q,Kt q⟫_ℝ∂sphereVolume n:=by
      apply integral_congr_ae
      filter_upwards [actualChamberTL2_ae hM hc (F j).hf] with q hq
      change ⟪actualChamberTL2 hM hc (F j).hf q,Kt q⟫_ℝ=_
      rw [hq]
    have hPe:(∫q,⟪(F j).p hM hc q,D q⟫_ℝ∂sphereVolume n)=∫q,⟪actualChamberP M c (F j).f q,D q⟫_ℝ∂sphereVolume n:=by
      apply integral_congr_ae
      filter_upwards [actualChamberPL2_ae hM hc (F j).hf] with q hq
      change ⟪actualChamberPL2 hM hc (F j).hf q,D q⟫_ℝ=_
      rw [hq]
    rw [hTe,hPe]
    have hW:=poisson_fullTensor_weak_jump_separate hM hc (F j).hf (F j).trace (F j).charge hH hTan
    exact hW.trans (congrArg₂ (·+·) (integral_congr_ae (ae_of_all _ fun q=>by
      unfold actualChamberT Kt glueSphereRegions Set.piecewise;dsimp only;split <;> rfl)) rfl)
  have h₁ := hVal.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=Nlp))
  have h₂ := (hT.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=Clp))).add
    (hP.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=Dlp)))
  have hEq := tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall fun j=>(hTest j).symm))
  rwa [hNpair hb,hTpair,hPpair] at hEq

end YauGap.Limit
