module

public import YauGap.Hodge.PoissonFullTensorWeak

@[expose] public noncomputable section
open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology
open Set Metric Filter Function MeasureTheory
open YauGap.Geometry YauGap.Separation YauGap.Harmonic YauGap.Limit

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n→Bool}
local notation "V" => LocalAmbient n

theorem poissonTensor_projection_continuousAt {q:V} {D:V→V}
    (hD:ContinuousAt D q) : ContinuousAt (fun y=>sphereTangentProjection y (D y)) q := by
  simp_rw [sphereTangentProjection_apply]
  have hid : ContinuousAt (fun y:V=>y) q := continuousAt_id
  have hi : ContinuousAt (fun y:V=>⟪y,D y⟫_ℝ) q := hid.inner hD
  exact hD.sub (hi.smul hid)

theorem poissonTensor_covariant_column_continuousAt {q:V} (hq:‖q‖=1) {W:V→V}
    (hW:ContDiffAt ℝ ∞ W q) {U:V→V} (hU:ContinuousAt U q) :
    ContinuousAt (fun y=>covariantDerivative W y (U y)) q := by
  have hq0 : q≠0 := by intro h; simp [h] at hq
  have hW' := contDiffAt_radialTangentField hq0
    (show ContDiffAt ℝ ∞ W (radialRetraction q) by rw [radialRetraction_eq_self_of_norm_eq_one hq]; exact hW)
  exact poissonTensor_projection_continuousAt ((hW'.continuousAt_fderiv (by simp)).clm_apply hU)

theorem poissonTensor_pair_continuousAt {q:V} (hq:‖q‖=1) {W:V→V}
    (hW:ContDiffAt ℝ ∞ W q) {H:V→V→L[ℝ]V} (hH:ContDiff ℝ ∞ H) :
    ContinuousAt (fun y=>⟪covariantCoordinates (covariantDerivative W y),
      covariantCoordinates (H y)⟫_ℝ) q := by
  simp_rw [poissonTensor_covariant_pair]
  apply tendsto_finsetSum
  intro i _
  exact (poissonTensor_covariant_column_continuousAt hq hW continuousAt_const).inner
    (hH.continuous.continuousAt.clm_apply continuousAt_const)

theorem poissonFullTensorDiv_continuousAt {q:V} (hq:‖q‖=1) {H:V→V→L[ℝ]V}
    (hH:ContDiff ℝ ∞ H) : ContinuousAt (poissonFullTensorDiv H) q := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hq0 : q≠0 := by intro h; simp [h] at hq
  unfold poissonFullTensorDiv poissonTensorDivBasis
  apply tendsto_finsetSum
  intro i _
  change ContinuousAt (fun y=>poissonTensorDivRow H y (e i) (e i)) q
  unfold poissonTensorDivRow
  have hD : ContinuousAt (fun y=>traceCLM n (covariantDerivative (fun _ : V=>e i) y)) q := by
    simp_rw [←sphereDivergence_radial_eq_traceCovariant]
    exact continuousAt_sphereDivergence_of_contDiffAt
      (contDiffAt_radialTangentField hq0 (contDiff_const (c:=e i) :
        ContDiff ℝ 1 (fun _ : V=>e i)).contDiffAt)
  exact (poissonTensor_covariant_column_continuousAt hq
    (hH.clm_apply contDiff_const).contDiffAt
    (poissonTensor_projection_continuousAt continuousAt_const)).add
    (hD.smul (contDiffAt_radialTangentField hq0
      (hH.clm_apply contDiff_const).contDiffAt).continuousAt)

theorem poissonTensor_divPair_continuousAt {q:V} (hq:‖q‖=1) {W:V→V}
    (hW:ContDiffAt ℝ ∞ W q) {H:V→V→L[ℝ]V} (hH:ContDiff ℝ ∞ H) :
    ContinuousAt (fun y=>⟪radialTangentField W y,poissonFullTensorDiv H y⟫_ℝ) q := by
  have hq0 : q≠0 := by intro h; simp [h] at hq
  exact (contDiffAt_radialTangentField hq0
    (show ContDiffAt ℝ ∞ W (radialRetraction q) by rw [radialRetraction_eq_self_of_norm_eq_one hq]; exact hW)).continuousAt.inner
    (poissonFullTensorDiv_continuousAt hq hH)

/-- Separate Bochner integrability for both terms of the literal weak tensor identity. -/
theorem poisson_fullTensor_bulk_integrable (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    {f:Bool→V→ℝ} (hf:∀ s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q)
    {H:V→V→L[ℝ]V} (hH:ContDiff ℝ ∞ H) :
    Integrable (fun q=>⟪covariantCoordinates (glueSphereRegions M c
        (fun s=>covariantDerivative (gradient (f s))) q),covariantCoordinates (H q)⟫_ℝ) (sphereVolume n) ∧
      Integrable (fun q=>⟪glueSphereRegions M c (fun s=>radialTangentField (gradient (f s))) q,
        poissonFullTensorDiv H q⟫_ℝ) (sphereVolume n) := by
  let Ω := sphere (0:V) 1 \ M
  let A (s:Bool) (q:V) := ⟪covariantCoordinates (covariantDerivative (gradient (f s)) q),
    covariantCoordinates (H q)⟫_ℝ
  let B (s:Bool) (q:V) := ⟪radialTangentField (gradient (f s)) q,poissonFullTensorDiv H q⟫_ℝ
  have hN (s:Bool) (q:V) (hq:q∈closure (region M c s)) : ‖q‖=1 := by
    have hh := closure_minimal ((region_subset M c s).trans sdiff_subset) isClosed_sphere hq
    simpa only [mem_sphere,dist_zero_right] using hh
  have hA : IntegrableOn (glueSphereRegions M c A) Ω μHE[n+1] :=
    integrableOn_glueSphereRegions hM hc (fun s q hq=>
      (poissonTensor_pair_continuousAt (hN s q hq)
        (contDiffAt_sphereGradient_of_contDiffAt (hf s q hq)) hH).continuousWithinAt)
  have hB : IntegrableOn (glueSphereRegions M c B) Ω μHE[n+1] :=
    integrableOn_glueSphereRegions hM hc (fun s q hq=>
      (poissonTensor_divPair_continuousAt (hN s q hq)
        (contDiffAt_sphereGradient_of_contDiffAt (hf s q hq)) hH).continuousWithinAt)
  rw [sphereVolume_eq_chamberVolume hM]
  constructor
  · apply hA.congr_fun _ (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
    intro q hq
    have hq' : q∈region M c false∪region M c true := by rwa [region_union]
    have hOne (s:Bool) (hs:q∈region M c s) :
      glueSphereRegions M c A q=⟪covariantCoordinates (glueSphereRegions M c
        (fun s=>covariantDerivative (gradient (f s))) q),covariantCoordinates (H q)⟫_ℝ := by
      rw [eqOn_glueSphereRegions _ s hs,eqOn_glueSphereRegions _ s hs]
    exact hq'.elim (hOne false) (hOne true)
  · apply hB.congr_fun _ (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
    intro q hq
    have hq' : q∈region M c false∪region M c true := by rwa [region_union]
    have hOne (s:Bool) (hs:q∈region M c s) :
      glueSphereRegions M c B q=⟪glueSphereRegions M c
        (fun s=>radialTangentField (gradient (f s))) q,poissonFullTensorDiv H q⟫_ℝ := by
      rw [eqOn_glueSphereRegions _ s hs,eqOn_glueSphereRegions _ s hs]
    exact hq'.elim (hOne false) (hOne true)

theorem poisson_fullTensor_weak_jump_separate (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {f : Bool→V→ℝ} (hf : ∀ s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q)
    {a b : V→ℝ} (hTrace : ∀ s,EqOn (f s) a M)
    (hCharge : EqOn b (sphereTraceCharge M c f) M)
    {H : V→V→L[ℝ]V} (hH : ContDiff ℝ ∞ H)
    (hTan : ∀ q,‖q‖=1→∀ u,⟪q,H q u⟫_ℝ=0) :
    (∫ q in M,b q*⟪outwardSphereNormal M c q,H q (outwardSphereNormal M c q)⟫_ℝ ∂μHE[n]) =
      (∫ q, ⟪covariantCoordinates (glueSphereRegions M c
        (fun s=>covariantDerivative (gradient (f s))) q),covariantCoordinates (H q)⟫_ℝ ∂sphereVolume n)+
      ∫ q, ⟪glueSphereRegions M c (fun s=>radialTangentField (gradient (f s))) q,
          poissonFullTensorDiv H q⟫_ℝ ∂sphereVolume n := by
  have h := poisson_fullTensor_weak_jump hM hc hf hTrace hCharge hH hTan
  have hi := poisson_fullTensor_bulk_integrable hM hc hf hH
  rwa [integral_add hi.1 hi.2] at h

end YauGap.Hodge
