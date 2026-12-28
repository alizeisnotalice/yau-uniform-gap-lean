module
public import YauGap.Hodge.ActualProductTestWedgePatchGeometry

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators NNReal Classical
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Exact normal single-layer restriction: the compact support of the
radial derivative means the enlarged local source carries the entire
normal potential at each smaller output point. -/
theorem actualProduct_normal_patch_eq {M:Set V}(hM:Hypersurface M){c:Round n→Bool}
    (weight t:ℝ)(k:ℝ→ℝ)(G:V→ℝ)(p x:V){r:ℝ}(hr:0<r)(ht:t≤r)
    (hx:‖x‖=1)(hxp:x∈ball p r):
    wedgeActualNormal M c weight t k G x=
      wedgeActualNormal M c weight t k ((closedBall p (2*r)).indicator G) x:=by
  unfold wedgeActualNormal
  apply integral_congr_ae
  filter_upwards[ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
  by_cases hB:y∈closedBall p (2*r)
  · rw[indicator_of_mem hB]
  · have hdist:r<dist x y:=by
      have hNo:2*r<dist y p:=lt_of_not_ge (fun h=>hB (mem_closedBall.mpr h))
      linarith [dist_triangle y x p,mem_ball.mp hxp,dist_comm y x]
    have hyS:‖y‖=1:=hM.2.2.1 y hy
    let X:RoundSphere n:=⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
    let Y:RoundSphere n:=⟨y,mem_sphere_zero_iff_norm.mpr hyS⟩
    have hAng:=root_wedge_chord_le_angle Y X
    change dist y x≤Real.arccos ⟪x,y⟫_ℝ at hAng
    rw[dist_comm] at hAng
    have hangle:t<Real.arccos ⟪x,y⟫_ℝ:=ht.trans_lt (hdist.trans_le hAng)
    have hE:radialCompactGreen n weight t k=ᶠ[𝓝 (Real.arccos ⟪x,y⟫_ℝ)] (fun _=>0):=by
      filter_upwards[lt_mem_nhds hangle] with l hl
      exact radialCompactGreen_outer n weight t k hl.le
    have hD:deriv (radialCompactGreen n weight t k) (Real.arccos ⟪x,y⟫_ℝ)=0:=by
      rw[hE.deriv_eq,deriv_const]
    simp only[indicator_of_notMem hB,wedgeNormalCoefficient,hD,zero_mul,mul_zero,zero_smul]

theorem actualProduct_normal_measurable {M:Set V}(hM:Hypersurface M){c:Round n→Bool}
    (hc:GlobalSides (wall M) c) (weight t:ℝ)(k:ℝ→ℝ)(G:V→ℝ)(hG:Measurable G):
    Measurable (wedgeActualNormal M c weight t k G):=by
  let I(x y:V):V:=(G y*deriv (radialCompactGreen n weight t k) (Real.arccos ⟪x,y⟫_ℝ)*wedgeNormalAngle x y (rootWedgeNormalExt M c y))•
    directSphereTransport y x (rootWedgeNormalExt M c y)
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hmN:=root_wedge_normalExt_measurable hM hc
  have hMangle:Measurable (fun p:V×V=>wedgeNormalAngle p.1 p.2 (rootWedgeNormalExt M c p.2)):=by
    unfold wedgeNormalAngle wedgeAngularDirection roundProjection
    fun_prop
  have hD:Measurable (fun p:V×V=>deriv (radialCompactGreen n weight t k) (Real.arccos ⟪p.1,p.2⟫_ℝ)):=
    (measurable_deriv _).comp (Real.continuous_arccos.measurable.comp (measurable_fst.inner measurable_snd))
  have hT:Measurable (fun p:V×V=>directSphereTransport p.2 p.1 (rootWedgeNormalExt M c p.2)):=by unfold directSphereTransport;fun_prop
  -- The extended normal and its angle agree on the wall; the coefficient
  -- formula holds for every ambient output x.
  have hI:Measurable (Function.uncurry I):=(((hG.comp measurable_snd).mul hD).mul hMangle).smul hT
  have he:wedgeActualNormal M c weight t k G=(fun x=>∫y,I x y∂surfaceMeasure M):=by
    funext x
    unfold wedgeActualNormal
    apply integral_congr_ae
    filter_upwards[ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    unfold I wedgeNormalCoefficient
    rw[root_wedge_normalExt_eq hy,mul_assoc]
  rw[he]
  exact hI.stronglyMeasurable.integral_prod_right'.measurable

/-- Cover the exact active output by smaller balls. The whole normal
wedge energy is dominated by the sum of the physically restricted
normal wedge energies. No sum of independently selected annuli occurs. -/
theorem actualProduct_normal_patch_cover {M:Set V}(hM:Hypersurface M){c:Round n→Bool}(hc:GlobalSides (wall M) c)
    (I:Finset V)(r:ℝ)(hr:0<r)(weight t:ℝ)(ht:t≤r)(k:ℝ→ℝ)
    (G:V→ℝ)(hG:Measurable G)(v:V→V)(hv:Measurable v)
    (U:Set V)(hU:U⊆⋃p∈I,ball p r)(hV:∀x∉U,v x=0):
    (∫⁻x,ENNReal.ofReal (rootWedgeSquared (wedgeActualNormal M c weight t k G x) (v x))∂sphereVolume n)
      ≤∑p∈I,∫⁻x,ENNReal.ofReal (rootWedgeSquared (wedgeActualNormal M c weight t k ((closedBall p (2*r)).indicator G) x)
        ((ball p r).indicator v x))∂sphereVolume n:=by
  let E(p x:V):ℝ≥0∞:=ENNReal.ofReal (rootWedgeSquared
    (wedgeActualNormal M c weight t k ((closedBall p (2*r)).indicator G) x) ((ball p r).indicator v x))
  have hE(p:V):Measurable (E p):=by
    have hN:=actualProduct_normal_measurable hM hc weight t k ((closedBall p (2*r)).indicator G)
      (hG.indicator measurableSet_closedBall)
    have hV:=hv.indicator (s:=ball p r) measurableSet_ball
    unfold E rootWedgeSquared
    fun_prop
  have hS:∀ᵐ x∂sphereVolume n,x∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  calc
    _≤∫⁻x,∑p∈I,E p x∂sphereVolume n:=by
      apply lintegral_mono_ae
      filter_upwards[hS] with x hx
      by_cases hxU:x∈U
      · obtain ⟨p,hp,hxp⟩:=mem_iUnion₂.mp (hU hxU)
        have he:=actualProduct_normal_patch_eq hM (c:=c) weight t k G p x hr ht hx hxp
        have hEq:E p x=ENNReal.ofReal (rootWedgeSquared (wedgeActualNormal M c weight t k G x) (v x)):=by
          unfold E
          rw[indicator_of_mem hxp,←he]
        rw[←hEq]
        exact Finset.single_le_sum (f:=fun p=>E p x) (fun _ _=>zero_le) hp
      · rw[hV x hxU]
        simp[rootWedgeSquared]
    _=_:=lintegral_finsetSum _ fun p _=>hE p

end YauGap.Hodge
