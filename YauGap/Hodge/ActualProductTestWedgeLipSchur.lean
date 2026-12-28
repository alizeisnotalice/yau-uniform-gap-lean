module
public import YauGap.Hodge.ActualProductTestWedgeLipTangent
public import YauGap.Rotation.RootWedgeNormalGrouped
public import YauGap.Rotation.RootWedgeScaleAssembly

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset ContinuousLinearMap
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators
set_option maxHeartbeats 2500000
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => sphere (0:V) 1
theorem actualProduct_wedge_lip_tangential_schur {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t D κ C:ℝ}{k:ℝ→ℝ}(hweight:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hD:0≤D)(hκ:0≤κ)(hC:0≤C)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t, |radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {G:V→ℝ}(hG:Continuous G)(Sdata:ActualProductScalarData M G)(P Q:Set V)(hP:MeasurableSet P)
    (hSupport:∀ y∈M,y∉P→G y=0∧intrinsicTraceGradient M G y=0)
    (hRow:∀x s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n))
    (hCol:∀y s,0<s→s≤t→((sphereVolume n).restrict Q) (ball y s)≤ENNReal.ofReal (C*s^(n+1))) :
    (∫⁻ x,ENNReal.ofReal (‖wedgeActualTangential M weight t k G x‖^2)∂(sphereVolume n).restrict Q)≤
      ENNReal.ofReal (12*(((3*(n:ℝ)+7)*D)^2)*((2:ℝ)^(n-1))^2*κ*C*t^3)*
        (∫⁻ y,(ENNReal.ofReal (|G y|+‖intrinsicTraceGradient M G y‖))^2∂(surfaceMeasure M).restrict P) := by
  classical
  let μ:Measure V:=(surfaceMeasure M).restrict P
  let ν:Measure V:=(sphereVolume n).restrict Q
  let d:=n-1
  let A:=fun y=>ENNReal.ofReal (|G y|+‖intrinsicTraceGradient M G y‖)
  have hAm : Measurable A:=(hG.abs.measurable.add (intrinsicTraceGradient_measurable hM G).norm).ennreal_ofReal
  letI:IsFiniteMeasure (sphereVolume n):=finite_sphereVolume n
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hνM : ∀ᵐ x∂ν, x∉M := ae_restrict_of_ae (ae_iff.2 (by simpa only [not_not,ofPred_mem_eq] using Limit.sphereVolume_interface_null hM))
  have hνS : ∀ᵐ x∂ν,‖x‖=1 := by
    have hU:∀ᵐ x∂sphereVolume n,x∈unitSphere n:=by
      change ∀ᵐ x∂(μHE[n+1]:Measure V).restrict (unitSphere n),x∈unitSphere n
      exact ae_restrict_mem (isCompact_unitSphere n).measurableSet
    exact ae_restrict_of_ae hU
  have hMems : ∀ᵐ y∂surfaceMeasure M,y∈M := ae_restrict_mem hM.1.measurableSet
  have hRow' : ∀x s,0<s→s≤t→μ (ball x s)≤ENNReal.ofReal (κ*s^(d+1)) := by
    have he:d+1=n:=by dsimp[d];omega
    simpa only [he] using hRow
  have hCol' : ∀x s,0<s→s≤t→ν (ball x s)≤ENNReal.ofReal (C*s^(d+2)) := by
    have he:d+2=n+1:=by dsimp[d];omega
    simpa only [he] using hCol
  let C₁:=ENNReal.ofReal ((3*(n:ℝ)+7)*D)
  have hPBound : ∀ᵐ x∂ν,ENNReal.ofReal (‖wedgeActualTangential M weight t k G x‖^2)≤
      C₁^2*(∫⁻ y,rootWedgeMetricTruncated d t x y*A y∂μ)^2 := by
    filter_upwards[hνM,hνS] with x hxM hxS
    rw [ENNReal.ofReal_pow (norm_nonneg _),←mul_pow]
    apply pow_le_pow_left₀ (by positivity) _ 2
    refine (actualProduct_wedge_lip_tangential_order hM hweight ht htπ hD hI hK hG Sdata hxS hxM).trans ?_
    apply mul_le_mul_right
    calc
      _≤∫⁻ y,P.indicator (fun y=>rootWedgeMetricTruncated d t x y*A y) y∂surfaceMeasure M:=by
        apply lintegral_mono_ae
        filter_upwards[hMems] with y hy
        by_cases hPy:y∈P
        · rw [indicator_of_mem hPy]
          simp only [A]
          exact mul_le_mul_left (root_wedge_order_kernel_le_metric hn hxS (hM.2.2.1 y hy) (fun h=>hxM (h.symm ▸hy)) t) _
        · have h:=hSupport y hy hPy
          simp [A,hy,h.1,h.2,indicator_of_notMem hPy]
      _=_:=lintegral_indicator hP _
  have hKmeas:Measurable (Function.uncurry (rootWedgeMetricTruncated (X:=V) d t)):=by
    have hm:Measurable (fun p:V×V=>dist p.1 p.2):=measurable_fst.dist measurable_snd
    unfold rootWedgeMetricTruncated Function.uncurry
    exact (measurable_const.div (hm.pow_const d)).ennreal_ofReal.ite
      ((measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)) measurable_const
  have hAct:Measurable (fun x=>∫⁻ y,rootWedgeMetricTruncated d t x y*A y∂μ):=
    (hKmeas.mul (hAm.comp measurable_snd)).lintegral_prod_right'
  calc
    _≤∫⁻ x,C₁^2*(∫⁻ y,rootWedgeMetricTruncated d t x y*A y∂μ)^2∂ν:=lintegral_mono_ae hPBound
    _=C₁^2*(∫⁻ x,(∫⁻ y,rootWedgeMetricTruncated d t x y*A y∂μ)^2∂ν):=lintegral_const_mul _ (hAct.pow_const 2)
    _≤C₁^2*(12*(ENNReal.ofReal (((2:ℝ)^d)^2*κ*C*t^3)*(∫⁻ y,A y^2∂μ))):=
      mul_le_mul_right (root_wedge_truncated_value_schur μ ν d ht hκ hC hRow' hCol' A hAm) _
    _=_:=by
      have hAeq:(∫⁻ y,A y^2∂μ)=(∫⁻ y,(ENNReal.ofReal (|G y|+‖intrinsicTraceGradient M G y‖))^2∂μ):=by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae hMems] with y hy
        rfl
      rw [hAeq]
      dsimp[C₁,d,μ]
      rw [←ENNReal.ofReal_pow (by positivity),←mul_assoc,←mul_assoc,mul_comm (ENNReal.ofReal _ ) 12,
        ←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num : 0≤(12:ℝ)),←ENNReal.ofReal_mul (by positivity)]
      congr 1
      congr 1
      ring

theorem actualProduct_wedge_continuous_potential_order {M:Set V}(hM:Hypersurface M)
    {weight t D:ℝ}{k:ℝ→ℝ}(hweight:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)(hD:0≤D)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t, |radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {G:V→ℝ}(hG:Continuous G){x:V}(hx:‖x‖=1)(hxM:x∉M):
    ENNReal.ofReal |wedgeActualPotential M weight t k G x|≤
      ENNReal.ofReal D*(∫⁻y,wedgeOrderOneKernel n t (Real.arccos ⟪x,y⟫_ℝ)*ENNReal.ofReal |G y|∂surfaceMeasure M):=by
  obtain ⟨J,hJ,hJc,hEq⟩:=wedge_kernel_extension hM hweight ht htπ hI x hx hxM
  have hI₁:Integrable (fun y=>G y*J y) (surfaceMeasure M):=
    surface_integrable_of_continuousOn hM (hG.continuousOn.mul hJ.continuous.continuousOn)
  have hEq' : (fun y=>G y*J y)=ᵐ[surfaceMeasure M] (fun y=>G y*wedgeActualGreen weight t k x y):=by
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    exact congrArg (fun z=>G y*z) (hEq y hy).self_of_nhds
  have hI₂:=hI₁.congr hEq'
  unfold wedgeActualPotential
  have hs(y:V):wedgeActualGreen weight t k y x=wedgeActualGreen weight t k x y:=by unfold wedgeActualGreen; rw [real_inner_comm y x]
  simp_rw [hs]
  refine (ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hI₂.abs (ae_of_all _ fun _=>abs_nonneg _)]
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
  let l:=Real.arccos ⟪x,y⟫_ℝ
  by_cases H:0<l∧l<t
  · rw [wedgeOrderOneKernel,if_pos H,←mul_assoc,←ENNReal.ofReal_mul hD,←ENNReal.ofReal_mul (mul_nonneg hD (Real.rpow_nonneg H.1.le _))]
    rw [abs_mul,mul_comm |G y|]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (hK l H) (abs_nonneg _)
  · have hz:radialCompactGreen n weight t k l=0:=by simp[radialCompactGreen,H]
    simp[wedgeActualGreen,l,hz,wedgeOrderOneKernel,H]

/-- Integrate the true tangential part on an actual output patch, using the
same source restriction P carrying both the profile and its intrinsic
gradient. The literal two-measure Schur bound yields t³. -/
theorem actualProduct_wedge_continuous_potential_schur {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t D κ C:ℝ}{k:ℝ→ℝ}(hweight:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hD:0≤D)(hκ:0≤κ)(hC:0≤C)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t, |radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {G:V→ℝ}(hG:Continuous G)(P Q:Set V)(hP:MeasurableSet P)
    (hSupport:∀ y∈M,y∉P→G y=0)
    (hRow:∀x s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n))
    (hCol:∀y s,0<s→s≤t→((sphereVolume n).restrict Q) (ball y s)≤ENNReal.ofReal (C*s^(n+1))) :
    (∫⁻ x,ENNReal.ofReal (|wedgeActualPotential M weight t k G x|^2)∂(sphereVolume n).restrict Q)≤
      ENNReal.ofReal (12*D^2*((2:ℝ)^(n-1))^2*κ*C*t^3)*
        (∫⁻ y,(ENNReal.ofReal (|G y|))^2∂(surfaceMeasure M).restrict P) := by
  classical
  let μ:Measure V:=(surfaceMeasure M).restrict P
  let ν:Measure V:=(sphereVolume n).restrict Q
  let d:=n-1
  let A:=fun y=>ENNReal.ofReal (M.piecewise (fun y=>|G y|) 0 y)
  have hAm : Measurable A:=(hG.abs.continuousOn.measurable_piecewise continuousOn_const hM.1.measurableSet).ennreal_ofReal
  letI:IsFiniteMeasure (sphereVolume n):=finite_sphereVolume n
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hνM : ∀ᵐ x∂ν, x∉M := ae_restrict_of_ae (ae_iff.2 (by simpa only [not_not,ofPred_mem_eq] using Limit.sphereVolume_interface_null hM))
  have hνS : ∀ᵐ x∂ν,‖x‖=1 := by
    have hU:∀ᵐ x∂sphereVolume n,x∈unitSphere n:=by
      change ∀ᵐ x∂(μHE[n+1]:Measure V).restrict (unitSphere n),x∈unitSphere n
      exact ae_restrict_mem (isCompact_unitSphere n).measurableSet
    exact ae_restrict_of_ae hU
  have hMems : ∀ᵐ y∂surfaceMeasure M,y∈M := ae_restrict_mem hM.1.measurableSet
  have hRow' : ∀x s,0<s→s≤t→μ (ball x s)≤ENNReal.ofReal (κ*s^(d+1)) := by
    have he:d+1=n:=by dsimp[d];omega
    simpa only [he] using hRow
  have hCol' : ∀x s,0<s→s≤t→ν (ball x s)≤ENNReal.ofReal (C*s^(d+2)) := by
    have he:d+2=n+1:=by dsimp[d];omega
    simpa only [he] using hCol
  let C₁:=ENNReal.ofReal D
  have hPBound : ∀ᵐ x∂ν,ENNReal.ofReal (|wedgeActualPotential M weight t k G x|^2)≤
      C₁^2*(∫⁻ y,rootWedgeMetricTruncated d t x y*A y∂μ)^2 := by
    filter_upwards[hνM,hνS] with x hxM hxS
    rw [ENNReal.ofReal_pow (abs_nonneg _),←mul_pow]
    apply pow_le_pow_left₀ (by positivity) _ 2
    refine (actualProduct_wedge_continuous_potential_order hM hweight ht htπ hD hI hK hG hxS hxM).trans ?_
    apply mul_le_mul_right
    calc
      _≤∫⁻ y,P.indicator (fun y=>rootWedgeMetricTruncated d t x y*A y) y∂surfaceMeasure M:=by
        apply lintegral_mono_ae
        filter_upwards[hMems] with y hy
        by_cases hPy:y∈P
        · rw [indicator_of_mem hPy]
          simp only [A,piecewise_eq_of_mem M _ _ hy]
          exact mul_le_mul_left (root_wedge_order_kernel_le_metric hn hxS (hM.2.2.1 y hy) (fun h=>hxM (h.symm ▸hy)) t) _
        · have h:=hSupport y hy hPy
          simp [A,hy,h,indicator_of_notMem hPy]
      _=_:=lintegral_indicator hP _
  have hKmeas:Measurable (Function.uncurry (rootWedgeMetricTruncated (X:=V) d t)):=by
    have hm:Measurable (fun p:V×V=>dist p.1 p.2):=measurable_fst.dist measurable_snd
    unfold rootWedgeMetricTruncated Function.uncurry
    exact (measurable_const.div (hm.pow_const d)).ennreal_ofReal.ite
      ((measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)) measurable_const
  have hAct:Measurable (fun x=>∫⁻ y,rootWedgeMetricTruncated d t x y*A y∂μ):=
    (hKmeas.mul (hAm.comp measurable_snd)).lintegral_prod_right'
  calc
    _≤∫⁻ x,C₁^2*(∫⁻ y,rootWedgeMetricTruncated d t x y*A y∂μ)^2∂ν:=lintegral_mono_ae hPBound
    _=C₁^2*(∫⁻ x,(∫⁻ y,rootWedgeMetricTruncated d t x y*A y∂μ)^2∂ν):=lintegral_const_mul _ (hAct.pow_const 2)
    _≤C₁^2*(12*(ENNReal.ofReal (((2:ℝ)^d)^2*κ*C*t^3)*(∫⁻ y,A y^2∂μ))):=
      mul_le_mul_right (root_wedge_truncated_value_schur μ ν d ht hκ hC hRow' hCol' A hAm) _
    _=_:=by
      have hAeq:(∫⁻ y,A y^2∂μ)=(∫⁻ y,(ENNReal.ofReal (|G y|))^2∂μ):=by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae hMems] with y hy
        simp [A,hy]
      rw [hAeq]
      dsimp[C₁,d,μ]
      rw [←ENNReal.ofReal_pow (by positivity),←mul_assoc,←mul_assoc,mul_comm (ENNReal.ofReal _ ) 12,
        ←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num : 0≤(12:ℝ)),←ENNReal.ofReal_mul (by positivity)]
      congr 1
      congr 1
      ring



end YauGap.Hodge
