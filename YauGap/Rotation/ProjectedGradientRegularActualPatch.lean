module
public import YauGap.Rotation.ProjectedGradientRegularChamberData
public import YauGap.Hodge.ActualProductTestWedgeDistanceBridge
public import YauGap.Rotation.AngularScaleGeometryAmbientBudget

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory MeasureTheory.Measure Metric Set Function
namespace YauGap.Rotation
open Geometry Harmonic Hodge Separation Sampling Limit

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "Sph" => RoundSphere n

/-- Genuine Borel representative of the normal angle on the original
interface, using the same normal with a measurable extension. -/
def projectedRegularBorelAngle (M:Set V)(c:Round n→Bool)(y z:V):ℝ≥0∞ :=
  ENNReal.ofReal ‖rootWedgeTangential (rootWedgeNormalExt M c y)
    (directSphereTransport z y (rootWedgeNormalExt M c z))‖

theorem projectedRegular_borelAngle_measurable {M:Set V}(hM:Hypersurface M)
    {c:Round n→Bool}(hc:GlobalSides (wall M) c):Measurable (Function.uncurry (projectedRegularBorelAngle M c)):=by
  have hN:=root_wedge_normalExt_measurable hM hc
  have hT:Measurable (fun p:V×V=>directSphereTransport p.2 p.1 (rootWedgeNormalExt M c p.2)):=
    (directSphereTransport_joint_measurable (n:=n)).comp
      (measurable_snd.prodMk (measurable_fst.prodMk (hN.comp measurable_snd)))
  exact (projectedRegular_wedge_norm_measurable _ _ (hN.comp measurable_fst) hT).ennreal_ofReal

theorem projectedRegular_borelAngle_eq {M:Set V}{c:Round n→Bool}{y z:V}(hy:y∈M)(hz:z∈M):
    projectedRegularBorelAngle M c y z=ENNReal.ofReal (projectedRegular_angle M c y z):=by
  unfold projectedRegularBorelAngle projectedRegular_angle
  rw [root_wedge_normalExt_eq hy,root_wedge_normalExt_eq hz]

/-- Literal case(a) on a physical patch for the actual continuous
chamber representative, measurable masked vector, exact regular
Hessian and finite weighted angular pair functional. -/
theorem projectedRegular_actual_chamber_patch (n:ℕ)(hn:1≤n):
    ∃ C D:ℝ,0<C∧0<D∧
    ∀ {M:Set (LocalAmbient n)}(hM:Hypersurface M){c:Round n→Bool}(hc:GlobalSides (wall M) c)
      {a b:LocalAmbient n→ℝ}(ha:ContDiff ℝ ∞ a)(hb:ContDiff ℝ ∞ b)
      (A:ActualChamberExtension hM hc a ha)
      (hPair:YauGap.Normal.IsNormalPair hM (surfaceL2 hM a ha.continuous) (surfaceL2 hM b hb.continuous))
      (S Q:Set (LocalAmbient n))(hS:MeasurableSet S)(hQ:MeasurableSet Q)
      (v:LocalAmbient n→LocalAmbient n)(hv:∀x,‖x‖=1→v x=gradient (radialExtension A.value) x∨v x=0)
      {t L κ κ₀ B Tθ:ℝ},0<t→12*t≤1→0≤L→0≤κ→0≤κ₀→0≤B→0≤Tθ→
      (∀y∈S,ball y (12*t)⊆Q)→
      (∀x∈Q∩(unitSphere n\M),‖gradient (radialExtension A.value) x‖≤L)→
      (∀z∈Q∩M,|b z|≤B)→
      let μ:=(surfaceMeasure M).restrict Q
      let τ:=(surfaceMeasure M).restrict S
      (∀x s,0<s→s≤12*t→μ (ball x s)≤ENNReal.ofReal (κ*s^n))→
      (∀x s,0<s→s≤12*t→τ (ball x s)≤ENNReal.ofReal (κ₀*s^n))→
      (projectedRegular_weightedPair μ τ n (projectedRegularBorelAngle M c) (10*t)≤ENNReal.ofReal Tθ)→
      (projectedRegular_normalPair μ τ n (projectedRegularBorelAngle M c) (12*t)≤ENNReal.ofReal Tθ)→
      rootWedgeProjectedEnergy n (rootWedgePhysicalSource M S) (rootWedgePhysicalOutput (n:=n) univ) t
        (fun y:RoundSphere n=>rootWedgeNormalExt M c y) (fun x:RoundSphere n=>v x)≤ENNReal.ofReal C*(
        (∫⁻y,ENNReal.ofReal (‖surfaceGradient M a y‖^2)∂τ)+
        ENNReal.ofReal ((D*t*L)^2)*τ univ+
        ENNReal.ofReal (κ₀*2*t)*(∫⁻z in Q,ENNReal.ofReal (A.hessianEnergyDensity z)∂sphereVolume n)+
        ENNReal.ofReal (κ*2*t*(2*B^2*(Tθ+120*κ*t*τ.real univ)))) :=by
  obtain ⟨V₀,hV₀,hVol⟩:=actualProduct_global_volume_growth n
  obtain ⟨C,hC,hReg⟩:=projectedRegular_case_a_hessian_patch_custom n hn V₀ hV₀
  let C₀:=1+V₀*(2:ℝ)^(n+1)
  let D:=2*(2+10*V₀*(2:ℝ)^(n+1))
  refine ⟨C₀*C,D,by dsimp[C₀];positivity,by dsimp[D];positivity,?_⟩
  intro M hM c hc a b ha hb A hPair S Q hS hQ v hv t L κ κ₀ B Tθ ht ht1 hL hκ hκ₀ hB hTθ hLocal hGrad hCharge
  dsimp only
  intro hArea hCenter hT₁ hT₂
  let h:=2*t
  let f:=projectedRegularChambers A
  let μ:Measure (LocalAmbient n):=(surfaceMeasure M).restrict Q
  let τ:Measure (LocalAmbient n):=(surfaceMeasure M).restrict S
  let τS:=rootWedgePhysicalSource M S
  haveI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  haveI:IsFiniteMeasure τS:=root_wedge_source_finite hM hS
  haveI:IsFiniteMeasure τ:=inferInstance
  haveI:IsFiniteMeasure μ:=inferInstance
  have hMap:τS.map Subtype.val=τ:=root_wedge_source_map hM hS
  have hSupp:∀ᵐ y:RoundSphere n ∂τS,y.val∈S∩M:=by
    have h:∀ᵐ y∂τ,y∈S∩M:=(ae_restrict_mem hS).and (ae_restrict_of_ae (ae_restrict_mem hM.1.measurableSet))
    rw [←hMap] at h
    exact (ae_map_iff measurable_subtypeVal.aemeasurable (hS.inter hM.1.measurableSet)).mp h
  let θ:=projectedRegularBorelAngle M c
  have hF:∀s,ContDiff ℝ ∞ (f s):=projectedRegular_chambers_smooth A
  have hTr:∀s,EqOn (f s) a M:=projectedRegular_chambers_trace A
  have hRep:EqOn A.value (glueSphereRegions M c f) (unitSphere n):=projectedRegular_chambers_value A
  have hCh:EqOn b (sphereTraceCharge M c f) M:=projectedRegular_chambers_charge A hb hPair
  obtain ⟨g,F,J,hg,hFm,hJ,hgE,hFE,hJE⟩:=projectedRegular_exists_representatives hM hc f hF b hCh
  obtain ⟨H,hHm,hHE⟩:=projectedRegular_exists_hessian_rep hM hc f hF A.value hRep F hFm hFE
  have hA:∀ᵐ y∂τ,∀ᵐ z∂μ,J y z≤ENNReal.ofReal B*(θ y z+ENNReal.ofReal (2*dist z y)):=by
    filter_upwards [ae_restrict_of_ae (ae_restrict_mem (μ:=μHE[n]) hM.1.measurableSet)] with y hy
    filter_upwards [ae_restrict_mem hQ,ae_restrict_of_ae (ae_restrict_mem (μ:=μHE[n]) hM.1.measurableSet)] with z hzQ hz
    dsimp only [θ]
    rw [hJE y hy z hz,projectedRegular_jumpSize,ENNReal.ofReal_mul (abs_nonneg _),ENNReal.ofReal_add
      (projectedRegular_angle_nonneg y z) (by positivity),projectedRegular_borelAngle_eq hy hz]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hCharge z ⟨hzQ,hz⟩)) _
  have hh:0<h:=by dsimp[h];positivity
  let J₀:=2*B^2*(Tθ+60*κ*h*τ.real univ)
  have hJ₀:0≤J₀:=by dsimp[J₀];positivity
  have hT₁':projectedRegular_weightedPair μ τ n θ (5*h)≤ENNReal.ofReal Tθ:=by
    rw [show 5*h=10*t by dsimp[h];ring];exact hT₁
  have hT₂':projectedRegular_normalPair μ τ n θ (h+5*h)≤ENNReal.ofReal Tθ:=by
    rw [show h+5*h=12*t by dsimp[h];ring];exact hT₂
  obtain ⟨hJc,hJf⟩:=projectedRegular_weighted_charge_controls μ τ n (m:=τ.real univ) hh hκ hB hTθ measureReal_nonneg
    (by rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)])
    (fun x s hs hst=>hArea x s hs (by dsimp[h] at hst;linarith)) J θ hJ
    (projectedRegular_borelAngle_measurable hM hc) hA hT₁' hT₂'
  have hVolQ:∀x s,0<s→s≤5*h→((sphereVolume n).restrict Q) (ball x s)≤ENNReal.ofReal (V₀*s^(n+1)):=by
    intro x s hs _
    exact ((Measure.restrict_le_self) _).trans (hVol x s hs)
  have hR:=hReg M c hM hc f hF a b A.value hTr hCh hRep S Q hS hQ hh (by dsimp[h];linarith)
    hL hκ hκ₀ hJ₀ (fun y hy=>by rw [show 6*h=12*t by dsimp[h];ring];exact hLocal y hy)
    hGrad τS hSupp hVolQ
    (fun x s hs hst=>hArea x s hs (by dsimp[h] at hst;linarith))
    (fun x s hs hst=>by rw [hMap];exact hCenter x s hs (by dsimp[h] at hst;linarith))
    g F H J hg hFm hHm hJ hgE hFE hHE hJE (by rw [hMap];exact hJc) (by rw [hMap];exact hJf)
  obtain ⟨K,hLip⟩:=actualProduct_chamber_sphere_lip A
  obtain ⟨ψ,hψ,hEq⟩:=hLip.extend_real
  have hInt(y:RoundSphere n):Integrable (projectedGradientEnergy M A.value y) (projectedGradientBallProbability y (2*t)):=by
    have hG:projectedGradientEnergy M A.value y=projectedGradientEnergy M ψ y:=by
      funext x
      unfold projectedGradientEnergy
      rw [actualProduct_radial_congr hEq (mem_sphere_zero_iff_norm.mp x.property)]
    rw [hG]
    exact actualProduct_projected_ball_integrable hM hψ y (2*t) (by positivity) (by linarith)
  have hBridge:=root_wedge_projected_average_bridge (Q:=Q) hM hS hc A.value v hv ht (by linarith) hV₀
    (fun x=>hVol x (2*t) (by positivity)) hInt
  have hTrace:(∫⁻y,g y^2∂τ)=(∫⁻y,ENNReal.ofReal (‖surfaceGradient M a y‖^2)∂τ):=by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (ae_restrict_mem (μ:=μHE[n]) hM.1.measurableSet)] with y hy
    rw [hgE y hy,←ENNReal.ofReal_pow (norm_nonneg _),projectedRegular_chambers_surfaceGradient A hy]
  have hHess:(∫⁻z in Q,H z^2∂sphereVolume n)=(∫⁻z in Q,ENNReal.ofReal (A.hessianEnergyDensity z)∂sphereVolume n):=by
    apply lintegral_congr_ae
    have hOff:∀ᵐ z∂sphereVolume n,z∈unitSphere n\M:=by
      rw [←sphereVolume_eq_twoSided hM]
      filter_upwards [ae_restrict_mem (μ:=(μHE[n+1]:Measure (LocalAmbient n))) (isClosed_sphere.measurableSet.diff hM.1.measurableSet)] with z hz
      exact ⟨mem_sphere_zero_iff_norm.mp hz.1,hz.2⟩
    filter_upwards [ae_restrict_of_ae hOff] with z hZ
    rw [hHE z hZ,←ENNReal.ofReal_pow (projectedRegular_hessianSize_nonneg M c f _),projectedRegular_chambers_hessian_eq A hZ.1]
  rw [hMap,hTrace,hHess] at hR
  have hR':(∫⁻y,ENNReal.ofReal (projectedGradientBallEnergy M A.value y (2*t))∂τS)≤ENNReal.ofReal C*(
    (∫⁻y,ENNReal.ofReal (‖surfaceGradient M a y‖^2)∂τ)+ENNReal.ofReal ((D*t*L)^2)*τ univ+
    ENNReal.ofReal (κ₀*2*t)*(∫⁻z in Q,ENNReal.ofReal (A.hessianEnergyDensity z)∂sphereVolume n)+
    ENNReal.ofReal (κ*2*t*(2*B^2*(Tθ+120*κ*t*τ.real univ)))):=by
    rw [←ENNReal.ofReal_pow (by positivity),show (2+10*V₀*(2:ℝ)^(n+1))*h*L=D*t*L by dsimp[D,h];ring,
      show κ₀*h=κ₀*2*t by dsimp[h];ring,show κ*J₀*h=κ*2*t*(2*B^2*(Tθ+120*κ*t*τ.real univ)) by dsimp[J₀,h];ring] at hR
    exact hR
  refine hBridge.trans ((mul_le_mul_right hR' _).trans ?_)
  rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (show V₀*(2:ℝ)^(n+1)≤C₀ by dsimp[C₀];linarith) hC.le)) _

end YauGap.Rotation
