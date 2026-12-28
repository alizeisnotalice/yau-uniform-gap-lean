module

public import YauGap.Hodge.PoissonFullTensorPairing

@[expose] public noncomputable section
open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology
open Set Metric Filter Function MeasureTheory
open YauGap.Geometry YauGap.Separation YauGap.Harmonic YauGap.Limit

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n→Bool}
local notation "V" => LocalAmbient n
local notation "e" => EuclideanSpace.basisFun (Fin (n+2)) ℝ

theorem poissonTensor_charge_continuousOn (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {f : Bool→V→ℝ} (hf : ∀ s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q)
    {b : V→ℝ} (hb : EqOn b (sphereTraceCharge M c f) M) : ContinuousOn b M := by
  apply ContinuousOn.congr _ hb
  have hD (s : Bool) : ContinuousOn (fderiv ℝ (f s)) M := by
    intro q hq
    have hqs : q∈closure (region M c s) := by rw [hc.region_closure hM s]; exact Or.inr hq
    exact ((hf s q hqs).continuousAt_fderiv (by simp)).continuousWithinAt
  have hν := continuousOn_outwardSphereNormal hM hc
  exact ((hD false).clm_apply hν).add ((hD true).clm_apply hν.neg)

/-- Generalized weak tensor jump for the actual glued chamber gradients.
The ambient tensor test is smooth and takes values tangent to the sphere.
The second slot is tested in the true surface normal; no harmonicity
or eigenvalue hypothesis is used. -/
theorem poisson_fullTensor_weak_jump (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {f : Bool→V→ℝ} (hf : ∀ s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q)
    {a b : V→ℝ} (hTrace : ∀ s,EqOn (f s) a M)
    (hCharge : EqOn b (sphereTraceCharge M c f) M)
    {H : V→V→L[ℝ]V} (hH : ContDiff ℝ ∞ H)
    (hTan : ∀ q,‖q‖=1→∀ u,⟪q,H q u⟫_ℝ=0) :
    (∫ q in M,b q*⟪outwardSphereNormal M c q,H q (outwardSphereNormal M c q)⟫_ℝ ∂μHE[n]) =
      ∫ q, ⟪covariantCoordinates (glueSphereRegions M c
        (fun s=>covariantDerivative (gradient (f s))) q),covariantCoordinates (H q)⟫_ℝ+
        ⟪glueSphereRegions M c (fun s=>radialTangentField (gradient (f s))) q,
          poissonFullTensorDiv H q⟫_ℝ ∂sphereVolume n := by
  let Ω := sphere (0:V) 1 \ M
  let E (i:Fin (n+2)) := glueSphereRegions M c (fun s=>poissonTensorRankPair H (gradient (f s)) i)
  let B (i:Fin (n+2)) (q:V) := b q*⟪outwardSphereNormal M c q,radialTangentField (fun _ : V=>e i) q⟫_ℝ*
    ⟪outwardSphereNormal M c q,radialTangentField (fun y=>H y (e i)) q⟫_ℝ
  have hE (i:Fin (n+2)) : IntegrableOn (E i) Ω μHE[n+1] := by
    apply integrableOn_glueSphereRegions hM hc
    intro s q hq
    have hq1 : ‖q‖=1 := by
      have h := closure_minimal ((region_subset M c s).trans sdiff_subset) isClosed_sphere hq
      simpa only [mem_sphere,dist_zero_right] using h
    exact (poissonTensor_rank_continuousAt H (gradient (f s)) i q hq1
      (contDiffAt_sphereGradient_of_contDiffAt (hf s q hq)) hH).continuousWithinAt
  have hB (i:Fin (n+2)) : IntegrableOn (B i) M μHE[n] := by
    apply surface_integrable_of_continuousOn hM
    have hν := continuousOn_outwardSphereNormal hM hc
    have hRad {W:V→V} (hW:ContDiff ℝ ∞ W) : ContinuousOn (radialTangentField W) M := by
      intro q hq
      have hq1 := hM.2.2.1 q hq
      have hq0 : q≠0 := by intro h; simp [h] at hq1
      exact (contDiffAt_radialTangentField hq0 hW.contDiffAt).continuousAt.continuousWithinAt
    exact ((poissonTensor_charge_continuousOn hM hc hf hCharge).mul
      (hν.inner (hRad (W:=fun _ : V=>e i) contDiff_const))).mul
      (hν.inner (hRad (hH.clm_apply contDiff_const)))
  have hEq (i:Fin (n+2)) : (∫ q in Ω,E i q ∂μHE[n+1])=∫ q in M,B i q ∂μHE[n] :=
    weak_tensor_Hessian_jump hM hc hf hTrace hCharge (Y:=fun _ : V=>e i)
      (Z:=fun y=>H y (e i)) contDiff_const (hH.clm_apply contDiff_const)
  have hBoth : (∑ i,∫ q in Ω,E i q ∂μHE[n+1])=∑ i,∫ q in M,B i q ∂μHE[n] :=
    Finset.sum_congr rfl (fun i _=>hEq i)
  rw [←integral_finsetSum _ (fun i _=>hE i),←integral_finsetSum _ (fun i _=>hB i)] at hBoth
  have hLeft : EqOn (fun q=>∑ i,B i q)
      (fun q=>b q*⟪outwardSphereNormal M c q,H q (outwardSphereNormal M c q)⟫_ℝ) M := by
    intro q hq
    exact poissonTensor_normal_sum H q _ (hM.2.2.1 q hq)
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp
        (outwardSphereNormal_spec hM hc hq).2.2.1) (hTan q (hM.2.2.1 q hq)) (b q)
  have hRight : EqOn (fun q=>∑ i,E i q)
      (fun q=>⟪covariantCoordinates (glueSphereRegions M c
        (fun s=>covariantDerivative (gradient (f s))) q),covariantCoordinates (H q)⟫_ℝ+
        ⟪glueSphereRegions M c (fun s=>radialTangentField (gradient (f s))) q,
          poissonFullTensorDiv H q⟫_ℝ) Ω := by
    intro q hq
    have hq1 : ‖q‖=1 := by simpa only [mem_sphere,dist_zero_right] using hq.1
    have hq' : q∈region M c false∪region M c true := by rwa [region_union]
    have hOne (s : Bool) (hs : q∈region M c s) :
        (∑ i,E i q)=⟪covariantCoordinates (glueSphereRegions M c
          (fun s=>covariantDerivative (gradient (f s))) q),covariantCoordinates (H q)⟫_ℝ+
        ⟪glueSphereRegions M c (fun s=>radialTangentField (gradient (f s))) q,
          poissonFullTensorDiv H q⟫_ℝ := by
      simp only [E]
      rw [eqOn_glueSphereRegions _ s hs,eqOn_glueSphereRegions _ s hs]
      have hE' : (∑ i,glueSphereRegions M c (fun s=>poissonTensorRankPair H (gradient (f s)) i) q)=
          ∑ i,poissonTensorRankPair H (gradient (f s)) i q :=
        Finset.sum_congr rfl fun i _=>eqOn_glueSphereRegions _ s hs
      rw [hE']
      exact poissonTensor_rank_sum H (gradient (f s)) q hq1 (hTan q hq1)
    exact hq'.elim (hOne false) (hOne true)
  rw [setIntegral_congr_fun hM.1.measurableSet hLeft,
    setIntegral_congr_fun (isClosed_sphere.measurableSet.diff hM.1.measurableSet) hRight,
    sphereVolume_eq_twoSided hM] at hBoth
  exact hBoth.symm

/-- Genuine closed-sphere integration by parts for the same covariant
divergence and every smooth tangent tensor test. -/
theorem poisson_fullTensor_wholeSphere_stokes {H : V→V→L[ℝ]V}
    (hH : ContDiff ℝ ∞ H) (hTan : ∀ q,‖q‖=1→∀ u,⟪q,H q u⟫_ℝ=0)
    {W : V→V} (hW : ContDiff ℝ ∞ W) :
    (∫ q, ⟪covariantCoordinates (H q),covariantCoordinates (covariantDerivative W q)⟫_ℝ+
      ⟪poissonFullTensorDiv H q,radialTangentField W q⟫_ℝ ∂sphereVolume n)=0 := by
  let S := sphere (0:V) 1
  have hR (i:Fin (n+2)) : IntegrableOn (poissonTensorRankPair H W i) S μHE[n+1] := by
    have h : ContinuousOn (poissonTensorRankPair H W i) S := by
      intro q hq
      exact (poissonTensor_rank_continuousAt H W i q
        (by simpa only [S,mem_sphere,dist_zero_right] using hq) hW.contDiffAt hH).continuousWithinAt
    exact h.integrableOn_of_subset_isCompact (isCompact_sphere _ _) isClosed_sphere.measurableSet
      Subset.rfl measure_unitSphere_ne_top
  have hSt (i:Fin (n+2)) : (∫ q in S,poissonTensorRankPair H W i q ∂μHE[n+1])=0 := by
    let A := radialTangentField W
    let B := radialTangentField (fun y=>H y (e i))
    let C := radialTangentField (fun _ : V=>e i)
    let F := fun q=>⟪A q,B q⟫_ℝ • C q
    have hF (q:V) (hq:q≠0) : ContDiffAt ℝ ∞ F q :=
      ((contDiffAt_radialTangentField hq hW.contDiffAt).inner ℝ
        (contDiffAt_radialTangentField hq (hH.clm_apply contDiff_const).contDiffAt)).smul
        (contDiffAt_radialTangentField hq contDiff_const.contDiffAt)
    have hFt : ∀ q,‖q‖=1→⟪q,F q⟫_ℝ=0 := by
      intro q hq
      simp [F,C,real_inner_smul_right,inner_radialTangentField_position]
    have hh := integral_sphereDivergence_eq_zero_of_punctured hF hFt
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet (g:=poissonTensorRankPair H W i)
      (fun q hq=>poissonTensor_rank_divergence H W i q
        (by simpa only [mem_sphere,dist_zero_right] using hq) hW.contDiffAt hH)] at hh
    exact hh
  have hh : (∫ q in S,∑ i,poissonTensorRankPair H W i q ∂μHE[n+1])=0 := by
    rw [integral_finsetSum _ (fun i _=>hR i)]
    simp [hSt]
  rw [sphereVolume_eq_hausdorff_restrict]
  rw [setIntegral_congr_fun isClosed_sphere.measurableSet
    (g:=fun q=>⟪covariantCoordinates (H q),covariantCoordinates (covariantDerivative W q)⟫_ℝ+
      ⟪poissonFullTensorDiv H q,radialTangentField W q⟫_ℝ)] at hh
  · exact hh
  · intro q hq
    have hq1 : ‖q‖=1 := by simpa only [mem_sphere,dist_zero_right] using hq
    dsimp only
    rw [poissonTensor_rank_sum H W q hq1 (hTan q hq1),real_inner_comm
      (covariantCoordinates (covariantDerivative W q)),real_inner_comm (radialTangentField W q)]

end YauGap.Hodge
