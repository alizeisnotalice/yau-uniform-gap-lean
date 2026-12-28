module
public import YauGap.Rotation.IncrementWeakExteriorReceivers

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace MeasureTheory
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Limit
namespace YauGap.Rotation
variable {n:ℕ}{M:Set (LocalAmbient n)}{c:Round n→Bool}
local notation "V" => LocalAmbient n

def incrementMappedPair {Ω A B:Type*}[MeasurableSpace Ω]
    [NormedAddCommGroup A][InnerProductSpace ℝ A][NormedAddCommGroup B][InnerProductSpace ℝ B]
    {μ:Measure Ω}(L:A→L[ℝ]B)(u:Lp A 2 μ){g:Ω→B}(hg:MemLp g 2 μ):ℝ:=
  ⟪L.compLpL 2 μ u,hg.toLp g⟫_ℝ

theorem incrementMappedPair_eq {Ω A B:Type*}[MeasurableSpace Ω]
    [NormedAddCommGroup A][InnerProductSpace ℝ A][NormedAddCommGroup B][InnerProductSpace ℝ B]
    {μ:Measure Ω}(L:A→L[ℝ]B)(u:Lp A 2 μ){g:Ω→B}(hg:MemLp g 2 μ):
    incrementMappedPair L u hg=∫x,⟪L (u x),g x⟫_ℝ∂μ:=actualL2_mapped_pair_eq L u hg

def IncrementExteriorTests.bulk (D:IncrementExteriorTests M)(e:V)
    (pg pf:Lp V 2 (sphereVolume n))(Tg Tf:Lp (CovariantTensor n) 2 (sphereVolume n)):ℝ:=
  incrementMappedPair (ContinuousLinearMap.id ℝ V) pg D.hGp+
  incrementMappedPair (ContinuousLinearMap.id ℝ V) pf D.hFp+
  incrementMappedPair (actualTensorColumnCLM e) Tg D.hGt+
  incrementMappedPair (actualTensorColumnCLM e) Tf D.hFt

def IncrementExteriorTests.boundary (D:IncrementExteriorTests M)
    (Jg Jf:Lp V 2 (surfaceMeasure M))(bg bf:Lp ℝ 2 (surfaceMeasure M)):ℝ:=
  incrementMappedPair (ContinuousLinearMap.id ℝ V) Jg D.hGj+
  incrementMappedPair (ContinuousLinearMap.id ℝ V) Jf D.hFj+
  incrementMappedPair (ContinuousLinearMap.id ℝ ℝ) bg D.hGb+
  incrementMappedPair (ContinuousLinearMap.id ℝ ℝ) bf D.hFb

theorem incrementExterior_profile_pair
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {dg df:ℝ}(G:ActualSmoothPoissonCharge M c dg)(F:ActualSmoothPoissonCharge M c df)
    {ξ:V→ℝ}(hξ:ContDiff ℝ ∞ ξ){N X Y:V→V}
    (hN:ContDiff ℝ ∞ N)(hNTrace:EqOn N (outwardSphereNormal M c) M)
    (hX:ContDiff ℝ ∞ X)(hY:ContDiff ℝ ∞ Y)(e:V):
    let D:=incrementExteriorTests hM hc hξ hN hX hY e
    D.bulk e (G.p hM hc) (F.p hM hc) (G.T hM hc) (F.T hM hc)=
      D.boundary (G.J hM) (F.J hM) (G.bL2 hM) (F.bL2 hM):=by
  let D:=incrementExteriorTests hM hc hξ hN hX hY e
  let H(s:Bool):V→V:=incrementCompensatedColumn (G.f s) (F.f s) ξ e
  have H0:=increment_exterior_pairing_actual_general hM hc G.hf F.hf hξ G.hb F.hb
    G.trace F.trace G.charge F.charge hN hNTrace e hX hY
  rw [restrict_sphere_sdiff_hypersurface hM,←sphereVolume_eq_hausdorff_restrict] at H0
  change D.bulk e (G.p hM hc) (F.p hM hc) (G.T hM hc) (F.T hM hc)=
      D.boundary (G.J hM) (F.J hM) (G.bL2 hM) (F.bL2 hM)
  unfold IncrementExteriorTests.bulk IncrementExteriorTests.boundary
  simp only [incrementMappedPair_eq]
  let AP(q:V):ℝ:=⟪(G.p hM hc) q,D.Gp q⟫_ℝ
  let BP(q:V):ℝ:=⟪(F.p hM hc) q,D.Fp q⟫_ℝ
  let AT(q:V):ℝ:=⟪actualTensorColumnCLM e ((G.T hM hc) q),D.Gt q⟫_ℝ
  let BT(q:V):ℝ:=⟪actualTensorColumnCLM e ((F.T hM hc) q),D.Ft q⟫_ℝ
  let AJ(q:V):ℝ:=⟪(G.J hM) q,D.Gj q⟫_ℝ
  let BJ(q:V):ℝ:=⟪(F.J hM) q,D.Fj q⟫_ℝ
  let AB(q:V):ℝ:=⟪(G.bL2 hM) q,D.Gb q⟫_ℝ
  let BB(q:V):ℝ:=⟪(F.bL2 hM) q,D.Fb q⟫_ℝ
  let μ:=sphereVolume n
  let η:=surfaceMeasure M
  have hAP:Integrable AP μ:=incrementL2_mapped_integrable (ContinuousLinearMap.id ℝ V) (G.p hM hc) D.hGp
  have hBP:Integrable BP μ:=incrementL2_mapped_integrable (ContinuousLinearMap.id ℝ V) (F.p hM hc) D.hFp
  have hAT:Integrable AT μ:=incrementL2_mapped_integrable (actualTensorColumnCLM e) (G.T hM hc) D.hGt
  have hBT:Integrable BT μ:=incrementL2_mapped_integrable (actualTensorColumnCLM e) (F.T hM hc) D.hFt
  have hAJ:Integrable AJ η:=incrementL2_mapped_integrable (ContinuousLinearMap.id ℝ V) (G.J hM) D.hGj
  have hBJ:Integrable BJ η:=incrementL2_mapped_integrable (ContinuousLinearMap.id ℝ V) (F.J hM) D.hFj
  have hAB:Integrable AB η:=incrementL2_mapped_integrable (ContinuousLinearMap.id ℝ ℝ) (G.bL2 hM) D.hGb
  have hBB:Integrable BB η:=incrementL2_mapped_integrable (ContinuousLinearMap.id ℝ ℝ) (F.bL2 hM) D.hFb
  have hBulk:(∫q,AP q+BP q+AT q+BT q∂μ)=(∫q,AP q∂μ)+(∫q,BP q∂μ)+(∫q,AT q∂μ)+(∫q,BT q∂μ):=by
    have hABP:Integrable (fun q=>AP q+BP q) μ:=hAP.add hBP
    have hABT:Integrable (fun q=>AP q+BP q+AT q) μ:=hABP.add hAT
    rw [integral_add hABT hBT,integral_add hABP hAT,integral_add hAP hBP]
  have hSurf:(∫q,AJ q+BJ q+AB q+BB q∂η)=(∫q,AJ q∂η)+(∫q,BJ q∂η)+(∫q,AB q∂η)+(∫q,BB q∂η):=by
    have hABJ:Integrable (fun q=>AJ q+BJ q) η:=hAJ.add hBJ
    have hABB:Integrable (fun q=>AJ q+BJ q+AB q) η:=hABJ.add hAB
    rw [integral_add hABB hBB,integral_add hABJ hAB,integral_add hAJ hBJ]
  change (∫q,AP q∂μ)+(∫q,BP q∂μ)+(∫q,AT q∂μ)+(∫q,BT q∂μ)=
    (∫q,AJ q∂η)+(∫q,BJ q∂η)+(∫q,AB q∂η)+(∫q,BB q∂η)
  rw [←hBulk,←hSurf]
  refine (integral_congr_ae ?_).trans (H0.trans (integral_congr_ae ?_))
  · have hAE:∀ᵐ q∂sphereVolume n,q∈sphere 0 1\M:=by
      rw [sphereVolume_eq_hausdorff_restrict,←restrict_sphere_sdiff_hypersurface hM]
      exact ae_restrict_mem (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
    filter_upwards [hAE,actualChamberPL2_ae hM hc G.hf,actualChamberPL2_ae hM hc F.hf,
      actualChamberTL2_ae hM hc G.hf,actualChamberTL2_ae hM hc F.hf] with q hq hPg hPf hTg hTf
    have hq1:‖q‖=1:=mem_sphere_zero_iff_norm.mp hq.1
    have hq':q∈region M c false∪region M c true:=by rwa [region_union]
    let E(s:Bool)(q:V):ℝ:=exteriorComponent (H s) (radialTangentField X q) (radialTangentField Y q) q+
      ⟪H s q,incrementExteriorTestDiv X Y q⟫_ℝ
    change ⟪(G.p hM hc) q,D.Gp q⟫_ℝ+⟪(F.p hM hc) q,D.Fp q⟫_ℝ+
      ⟪actualTensorColumnCLM e ((G.T hM hc) q),D.Gt q⟫_ℝ+
      ⟪actualTensorColumnCLM e ((F.T hM hc) q),D.Ft q⟫_ℝ=glueSphereRegions M c E q
    change (G.p hM hc) q=actualChamberP M c G.f q at hPg
    change (F.p hM hc) q=actualChamberP M c F.f q at hPf
    change (G.T hM hc) q=actualChamberT M c G.f q at hTg
    change (F.T hM hc) q=actualChamberT M c F.f q at hTf
    rw [hPg,hPf,hTg,hTf]
    let L(q:V):ℝ:=⟪actualChamberP M c G.f q,D.Gp q⟫_ℝ+⟪actualChamberP M c F.f q,D.Fp q⟫_ℝ+
      ⟪actualTensorColumnCLM e (actualChamberT M c G.f q),D.Gt q⟫_ℝ+
      ⟪actualTensorColumnCLM e (actualChamberT M c F.f q),D.Ft q⟫_ℝ
    change L q=glueSphereRegions M c E q
    have hs(s:Bool)(hqs:q∈region M c s):L q=glueSphereRegions M c E q := by
      unfold L actualChamberP actualChamberT
      rw [eqOn_glueSphereRegions _ s hqs,eqOn_glueSphereRegions _ s hqs,
        eqOn_glueSphereRegions _ s hqs,eqOn_glueSphereRegions _ s hqs,eqOn_glueSphereRegions E s hqs,
        actualTensorColumnCLM_coords,actualTensorColumnCLM_coords]
      unfold E H
      rw [increment_compensated_exterior hq1 (G.hf s q (subset_closure hqs)) (F.hf s q (subset_closure hqs)) hξ.contDiffAt,
        increment_wedgeTest_pair,increment_wedgeTest_pair,increment_wedgeTest_pair,
        radialTangentField_eq (fun y=>covariantDerivative (gradient (F.f s)) y e) hq1 (by
          change ⟪q,sphereTangentProjection q _⟫_ℝ=0
          rw [real_inner_comm]
          exact inner_sphereTangentProjection_position hq1 _)]
      unfold D incrementExteriorTests incrementCompensatedColumn
      simp only [inner_sub_right,inner_sub_left,real_inner_smul_right,real_inner_smul_left]
      ring
    exact hq'.elim (hs false) (hs true)
  · filter_upwards [surfaceGradientL2_ae hM G.b (G.hb.of_le (by simp)),
      surfaceGradientL2_ae hM F.b (F.hb.of_le (by simp)),
      surfaceL2_ae hM G.b G.hb.continuous,surfaceL2_ae hM F.b F.hb.continuous] with q hg hf hvg hvf
    change (G.J hM) q=surfaceGradient M G.b q at hg
    change (F.J hM) q=surfaceGradient M F.b q at hf
    change (G.bL2 hM) q=G.b q at hvg
    change (F.bL2 hM) q=F.b q at hvf
    unfold AJ BJ AB BB
    rw [increment_surfaceWedgeTest_pair,hg,hf,hvg,hvf]
    unfold D incrementExteriorTests
    simp only [ContinuousLinearMap.id_apply,real_inner_smul_right,Real.inner_apply]
    ring

end YauGap.Rotation
