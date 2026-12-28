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
theorem actualProduct_wedge_measurable_normal_family {I:Type*}[Fintype I][MeasurableSpace I][MeasurableSingletonClass I]
    {M:Set V}(hM:Hypersurface M){c:Round n→Bool}(hc:GlobalSides (wall M) c)
    (P:I→Set V)(hP:∀i,MeasurableSet (P i)) (G:I→V→ℝ)(hG:∀i,Measurable (G i))
    (hSupport:∀i,∀y∈M,y∉P i→G i y=0)(A:ℝ)(hA:0≤A)(hGbd:∀i,∀y∈M,|G i y|≤A)
    (v:I→V→V)(hv:∀i,Measurable (v i))(hvt:∀i x,‖x‖=1→⟪x,v i x⟫_ℝ=0)
    (weight t:I→ℝ)(hw:∀i,0<weight i)(ht:∀i,0<t i)(htπ:∀i,t i≤Real.pi/2)
    (k:I→ℝ→ℝ)(hI:∀i,IntegrableOn (fun a=>k i a*(weight i*Real.sin a^n)) (Icc 0 (t i)))
    (D:ℝ)(hD:0≤D)(hDeriv:∀i,∀l∈Ioo 0 (t i), |deriv (radialCompactGreen n (weight i) (t i) (k i)) l|≤
      D*edgeWeight n (l/t i)/l^n)
    (B:ℝ≥0∞)
    (hE:∀j,(∑ i,∫⁻ x:S,ENNReal.ofReal (rootWedgeSquared
      (∫ y:S,(rootWedgeRadialFactor (radialCompactGreen n (weight i) (t i) (k i)) (t i)
        (rootWedgeDyadicRadius (t i) j) (fun x y=>rootWedgePhysicalAngle M c x y) x y * G i y) •
        directSphereTransport (y:V) (x:V) (rootWedgeNormalExt M c y)∂rootWedgePhysicalSource M (P i)) (v i x))
      ∂rootWedgePhysicalOutput (n:=n) univ)≤ENNReal.ofReal ((1/2:ℝ)^j)*B):
    (∑ i,∫⁻ x,ENNReal.ofReal (rootWedgeSquared (wedgeActualNormal M c (weight i) (t i) (k i) (G i) x) (v i x))∂sphereVolume n)≤12*B:=by
  classical
  let ν:=rootWedgePhysicalOutput (n:=n) univ
  let μ i:=rootWedgePhysicalSource M (P i)
  let K i:=radialCompactGreen n (weight i) (t i) (k i)
  let α (_:I)(x y:S):=rootWedgePhysicalAngle M c x y
  let N (_:I)(y:S):=rootWedgeNormalExt M c y
  let Vg (i:I)(x:S):=v i x
  let Gs (i:I)(y:S):=G i y
  let C (_:I):Set S:=Subtype.val ⁻¹' M
  letI:∀i,IsFiniteMeasure (μ i):=fun i=>root_wedge_source_finite hM (hP i)
  letI:IsFiniteMeasure ν:=root_wedge_output_finite _ MeasurableSet.univ
  have hα(i:I):Measurable (Function.uncurry (α i)):=by
    unfold α Function.uncurry rootWedgePhysicalAngle wedgeNormalAngle wedgeAngularDirection roundProjection
    have hN:=root_wedge_normalExt_measurable hM hc
    fun_prop
  have hN (i:I):Measurable (N i):=(root_wedge_normalExt_measurable hM hc).comp measurable_subtypeVal
  have hGm (i:I):Measurable (Gs i):=(hG i).comp measurable_subtypeVal
  have hVm (i:I):Measurable (Vg i):=(hv i).comp measurable_subtypeVal
  have hCv(i:I):IsClosed (C i):=hM.1.isClosed.preimage continuous_subtypeVal
  have hμ(i:I):(μ i) (C i)ᶜ=0:=ae_iff.mp (root_wedge_source_ae hM (hP i))
  have hν(i:I):ν (C i)=0:=by
    have h:=ae_iff.mp (root_wedge_output_off_ae hM (Q:=univ) MeasurableSet.univ)
    change (rootWedgePhysicalOutput (n:=n) univ) {x:S | (x:V)∈M}=0
    simpa only [not_not] using h
  have hInt(j:ℕ)(i:I)(x:S):Integrable (fun y=>(rootWedgeRadialFactor (K i) (t i) (rootWedgeDyadicRadius (t i) j) (α i) x y*Gs i y) •
        directSphereTransport (y:V) (x:V) (N i y)) (μ i):=by
    have hh:0<rootWedgeDyadicRadius (t i) j:=by unfold rootWedgeDyadicRadius;positivity [ht i]
    refine root_wedge_radial_factor_integrable (μ i) (K i) (ht i) hh hD hA (hDeriv i) (α i) (hα i)
      (fun x y=>root_wedge_angle_bound M c x y) (Gs i) (hGm i) ?_ (N i) (hN i) (root_wedge_normalExt_ae hM (hP i) hc) x
    filter_upwards[root_wedge_source_ae hM (hP i)] with y hy
    exact hGbd i y hy
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hh:=root_wedge_actual_full_normal_family ν μ K t ht α hα Gs hGm N Vg hN hVm C hCv hμ hν hInt B hE
  refine le_trans ?_ hh
  apply Finset.sum_le_sum
  intro i hi
  let f:V→ℝ≥0∞:=fun x=>ENNReal.ofReal (rootWedgeSquared (wedgeActualNormal M c (weight i) (t i) (k i) (G i) x) (v i x))
  let a:V→V:=fun x=>∫ y,(G i y*deriv (K i) (Real.arccos ⟪x,y⟫_ℝ)*rootWedgePhysicalAngle M c x y) •
    directSphereTransport y x (rootWedgeNormalExt M c y)∂(surfaceMeasure M).restrict (P i)
  have ha:Measurable a:=by
    have hmN:=root_wedge_normalExt_measurable hM hc
    have hMangle:=root_wedge_angle_measurable hM hc
    have hD':Measurable (fun p:V×V=>deriv (K i) (Real.arccos ⟪p.1,p.2⟫_ℝ)):=
      (measurable_deriv (K i)).comp (Real.continuous_arccos.measurable.comp (measurable_fst.inner measurable_snd))
    have hT:Measurable (fun p:V×V=>directSphereTransport p.2 p.1 (rootWedgeNormalExt M c p.2)):=by unfold directSphereTransport;fun_prop
    exact ((((hG i).comp measurable_snd).mul hD').mul hMangle |>.smul hT).stronglyMeasurable.integral_prod_right'.measurable
  let f':V→ℝ≥0∞:=fun x=>ENNReal.ofReal (rootWedgeSquared (a x) (v i x))
  have hf':Measurable f':=by unfold f' rootWedgeSquared;fun_prop
  have hvol:∀ᵐ x∂sphereVolume n,x∈unitSphere n∧x∉M:=by
    have hVm : ∀ᵐ x∂sphereVolume n,x∉M := ae_iff.2 (by simpa only [not_not,ofPred_mem_eq] using Limit.sphereVolume_interface_null hM)
    filter_upwards [ae_restrict_mem (μ:=(μHE[n+1]:Measure V)) (isCompact_unitSphere n).measurableSet,hVm] with x hx hy
    exact ⟨hx,hy⟩
  -- Equality of ambient and sphere integrals is checked through the actual
  -- measurable representatives, not by assuming globally smooth normals.
  have hmap:ν.map Subtype.val=sphereVolume n:=by simp[ν,root_wedge_output_map _ MeasurableSet.univ]
  have hEq:∀ᵐ x:S∂ν,f' x=ENNReal.ofReal (rootWedgeSquared
      (∫ y:S,(rootWedgeRadialFull (K i) (t i) x y*α i x y*Gs i y) • directSphereTransport (y:V) (x:V) (N i y)∂μ i) (Vg i x)):=by
    filter_upwards[root_wedge_output_off_ae hM (Q:=univ) MeasurableSet.univ] with x hx
    have hFull:=root_wedge_physical_normal_integral_eq hM (hP i) hc (hw i) (ht i) (htπ i) (hI i) (G i) (hG i) (hSupport i) x hx
    rw [hFull]
    unfold f' a wedgeActualNormal
    rw [←integral_indicator (hP i)]
    congr 2
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    by_cases hp:y∈P i
    · rw [indicator_of_mem hp,root_wedge_angle_eq hM hc (mem_sphere_zero_iff_norm.mp x.property) hy,root_wedge_normalExt_eq hy,wedgeNormalCoefficient,mul_assoc]
    · simp [indicator_of_notMem hp,hSupport i y hy hp]
  have hF: f =ᵐ[sphereVolume n] f':=by
    filter_upwards[hvol] with x hx
    let X:S:=⟨x,mem_sphere_zero_iff_norm.mpr hx.1⟩
    unfold f f' a wedgeActualNormal
    rw [←integral_indicator (hP i)]
    congr 2
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    by_cases hp:y∈P i
    · rw [indicator_of_mem hp,root_wedge_angle_eq hM hc hx.1 hy,root_wedge_normalExt_eq hy,wedgeNormalCoefficient,mul_assoc]
    · simp [indicator_of_notMem hp,hSupport i y hy hp]
  change (∫⁻ x,f x∂sphereVolume n)≤_
  rw [lintegral_congr_ae hF,←hmap,lintegral_map hf' measurable_subtypeVal,lintegral_congr_ae hEq]

theorem actualProduct_wedge_measurable_grouped_normal {R J:Type*}[Fintype R][Fintype J]
    [MeasurableSpace R][MeasurableSingletonClass R][MeasurableSpace J][MeasurableSingletonClass J]
    {M:Set V}(hM:Hypersurface M){c:Round n→Bool}(hc:GlobalSides (wall M) c)
    (P:R→Set V)(hP:∀i,MeasurableSet (P i)) (G:R→J→V→ℝ)(hG:∀i j,Measurable (G i j))
    (hSupport:∀i j,∀y∈M,y∉P i→G i j y=0)(A:ℝ)(hA:0≤A)
    (hGbd:∀i,∀y∈M,∑ j,(G i j y)^2≤A^2)
    (v:R→V→V)(hv:∀i,Measurable (v i))(hvt:∀i x,‖x‖=1→⟪x,v i x⟫_ℝ=0)
    (r weight δ:R→ℝ)(hr:∀i,0<r i)(hw:∀i,0<weight i)(hδ:∀i,0≤δ i)
    (σ b D:ℝ)(hσ:0≤σ)(hb:0<b)(hD:0≤D)(htπ:∀i,b*r i≤Real.pi/2)
    (k:R→ℝ→ℝ)(hI:∀i,IntegrableOn (fun a=>k i a*(weight i*Real.sin a^n)) (Icc 0 (b*r i)))
    (hDeriv:∀i,∀l∈Ioo 0 (b*r i),|deriv (radialCompactGreen n (weight i) (b*r i) (k i)) l|≤D*edgeWeight n (l/(b*r i))/l^n)
    (hRow:∀i x h,0<h→h≤b*r i→((surfaceMeasure M).restrict (P i)) (ball x h)≤ENNReal.ofReal (δ i*(σ/r i)*h^n))
    (E₀:ℝ≥0∞)
    (hProj:∀j,∑ i,ENNReal.ofReal (δ i)*rootWedgeProjectedEnergy n (rootWedgePhysicalSource M (P i))
      (rootWedgePhysicalOutput (n:=n) univ) (rootWedgeDyadicRadius (b*r i) j)
      (fun y=>rootWedgeNormalExt M c y) (fun x=>v i x)≤E₀):
    (∑ p:R×J,∫⁻ x,ENNReal.ofReal (rootWedgeSquared
      (wedgeActualNormal M c (weight p.1) (b*r p.1) (k p.1) (G p.1 p.2) x) (v p.1 x))∂sphereVolume n)
      ≤12*(ENNReal.ofReal ((D*2^n)^2*A^2*σ*b)*E₀):=by
  classical
  let ν:=rootWedgePhysicalOutput (n:=n) univ
  let μ i:=rootWedgePhysicalSource M (P i)
  let K i:=radialCompactGreen n (weight i) (b*r i) (k i)
  let α (x y:S):=rootWedgePhysicalAngle M c x y
  let N (y:S):=rootWedgeNormalExt M c y
  let Vg i (x:S):=v i x
  let Gs i j (y:S):=G i j y
  let B:=ENNReal.ofReal ((D*2^n)^2*A^2*σ*b)*E₀
  letI:∀i,IsFiniteMeasure (μ i):=fun i=>root_wedge_source_finite hM (hP i)
  letI:IsFiniteMeasure ν:=root_wedge_output_finite _ MeasurableSet.univ
  have hα:Measurable (Function.uncurry α):=by
    unfold α Function.uncurry rootWedgePhysicalAngle wedgeNormalAngle wedgeAngularDirection roundProjection
    have hN:=root_wedge_normalExt_measurable hM hc
    fun_prop
  have hNm:Measurable N:=(root_wedge_normalExt_measurable hM hc).comp measurable_subtypeVal
  have hGsingle(i:R)(j:J)(y:V)(hy:y∈M):|G i j y|≤A:=by
    have h:(G i j y)^2≤∑ m,(G i m y)^2:=Finset.single_le_sum (fun m _=>sq_nonneg (G i m y)) (Finset.mem_univ j)
    exact le_of_pow_le_pow_left₀ two_ne_zero hA (by rw [sq_abs];exact h.trans (hGbd i y hy))
  have hEach (l:ℕ)(i:R):
      (∑ j:J,∫⁻ x:S,ENNReal.ofReal (rootWedgeSquared
        (∫ y:S,(rootWedgeRadialFactor (K i) (b*r i) (rootWedgeDyadicRadius (b*r i) l) α x y*Gs i j y) •
          directSphereTransport (y:V) (x:V) (N y)∂μ i) (Vg i x))∂ν)≤
      ENNReal.ofReal ((D*2^n)^2*A^2*δ i*(σ/r i)*rootWedgeDyadicRadius (b*r i) l)*
        rootWedgeProjectedEnergy n (μ i) ν (rootWedgeDyadicRadius (b*r i) l) N (Vg i):=by
    have hh:0<rootWedgeDyadicRadius (b*r i) l:=by unfold rootWedgeDyadicRadius;positivity [hr i]
    have hle:=root_wedge_dyadicRadius_le (mul_nonneg hb.le (hr i).le) l
    refine root_wedge_normal_factor_profile_scale Finset.univ (μ i) ν (K i) n (mul_pos hb (hr i)) hh hD hA (hδ i)
      (div_nonneg hσ (hr i).le) (hDeriv i) α hα (fun x y=>root_wedge_angle_bound M c x y) (Gs i) ?_ ?_ N (Vg i) hNm
      ((hv i).comp measurable_subtypeVal) (root_wedge_normalExt_ae hM (hP i) hc)
      (fun x=>hvt i x (mem_sphere_zero_iff_norm.mp x.property)) ?_
    · intro j hj; exact (hG i j).comp measurable_subtypeVal
    · filter_upwards[root_wedge_source_ae hM (hP i)] with y hy
      exact hGbd i y hy
    · intro x
      rw [root_wedge_source_ball hM (hP i)]
      exact hRow i x _ hh hle
  have hBudget (l:ℕ): (∑ p:R×J,∫⁻ x:S,ENNReal.ofReal (rootWedgeSquared
        (∫ y:S,(rootWedgeRadialFactor (K p.1) (b*r p.1) (rootWedgeDyadicRadius (b*r p.1) l) α x y*Gs p.1 p.2 y) •
          directSphereTransport (y:V) (x:V) (N y)∂μ p.1) (Vg p.1 x))∂ν)≤ENNReal.ofReal ((1/2:ℝ)^l)*B:=by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum fun i _=>hEach l i).trans ?_
    let C₁:=ENNReal.ofReal ((D*2^n)^2*A^2*σ*b)
    have he (i:R):ENNReal.ofReal ((D*2^n)^2*A^2*δ i*(σ/r i)*rootWedgeDyadicRadius (b*r i) l)=
        ENNReal.ofReal ((1/2:ℝ)^l)*C₁*ENNReal.ofReal (δ i):=by
      rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold rootWedgeDyadicRadius
      field_simp [ne_of_gt (hr i)]
    simp_rw[he,mul_assoc]
    rw [←Finset.mul_sum,←Finset.mul_sum]
    exact mul_le_mul_right (mul_le_mul_right (hProj l) C₁) _
  exact actualProduct_wedge_measurable_normal_family hM hc (fun p:R×J=>P p.1) (fun p=>hP p.1)
    (fun p=>G p.1 p.2) (fun p=>hG p.1 p.2) (fun p=>hSupport p.1 p.2) A hA (fun p=>hGsingle p.1 p.2)
    (fun p=>v p.1) (fun p=>hv p.1) (fun p=>hvt p.1) (fun p=>weight p.1) (fun p=>b*r p.1)
    (fun p=>hw p.1) (fun p=>mul_pos hb (hr p.1)) (fun p=>htπ p.1) (fun p=>k p.1) (fun p=>hI p.1) D hD
    (fun p=>hDeriv p.1) B hBudget


end YauGap.Hodge
