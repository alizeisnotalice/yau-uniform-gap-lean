module
public import YauGap.Hodge.ActualProductTestProfileConstants
public import YauGap.Rotation.RootWedgeScaleAssembly

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset ContinuousLinearMap
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem actualProduct_wedge_continuous_gradient {M:Set V} (hM:Hypersurface M)
    {weight t:ℝ} {k:ℝ→ℝ} (hw:0<weight) (ht:0<t) (htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {G:V→ℝ} (hG:Continuous G) {x:V} (hx:‖x‖=1) (hxM:x∉M) :
    Integrable (fun y=>G y • roundGradient (wedgeActualGreen weight t k y) x) (surfaceMeasure M) ∧
    roundGradient (wedgeActualPotential M weight t k G) x=
      ∫ y,G y • roundGradient (wedgeActualGreen weight t k y) x ∂surfaceMeasure M := by
  obtain ⟨ε,hε,hSep⟩:=wedge_source_angle_neighborhood hM hx hxM
  let F (z y:V):ℝ:=G y*wedgeActualGreen weight t k y z
  let μ:=surfaceMeasure M
  letI : IsFiniteMeasure μ := surfaceMeasure_finite hM.1 hM.2.2.2.1
  let J(z y:V):ℝ:=wedgeActualGreen weight t k y z
  have hJ:ContDiffOn ℝ 1 J.uncurry (ball x ε ×ˢ M):=by
    have hφ:=wedgeAngleScalar_C1 (n:=n) hw ht htπ hI
    exact hφ.comp (contDiff_snd.inner ℝ contDiff_fst).contDiffOn (fun p hp=>hSep p.1 hp.1 p.2 hp.2)
  have hFC:ContinuousOn F.uncurry (ball x ε ×ˢ M):=(hG.comp continuous_snd).continuousOn.mul hJ.continuousOn
  let D(p:V×V):V→L[ℝ]ℝ:=G p.2•fderiv ℝ (fun z=>J z p.2) p.1
  have hDiff(z y:V)(hz:z∈ball x ε)(hy:y∈M):DifferentiableAt ℝ (fun w=>J w y) z:=by
    have hO:IsOpen {z:V|⟪y,z⟫_ℝ<1}:=isOpen_lt (innerSL ℝ y).continuous continuous_const
    exact ((wedge_angularGreen_C1 hw ht htπ hI y).contDiffAt (hO.mem_nhds (hSep z hz y hy))).differentiableAt_one
  have hDF(z y:V)(hz:z∈ball x ε)(hy:y∈M):HasFDerivAt (fun w=>F w y) (D (z,y)) z:=
    (hDiff z y hz hy).hasFDerivAt.const_mul (G y)
  have hDC:ContinuousOn D (ball x ε ×ˢ M):=(hG.comp continuous_snd).continuousOn.smul
    ((hJ.fderiv_left (n:=0) isOpen_ball).continuousOn)
  have hD'f:ContinuousOn (fun p:V×V=>fderiv ℝ (fun z=>F z p.2) p.1) (ball x ε ×ˢ M):=
    hDC.congr (fun p hp=>(hDF p.1 p.2 hp.1 hp.2).fderiv)
  have hFin:(μHE[n]:Measure V) M≠⊤:=by simpa [μ,surfaceMeasure] using measure_ne_top μ univ
  have hD:=hasFDerivAt_integral_of_continuousOn_fderiv (μ:=(μHE[n]:Measure V)) (F:=F) (u:=ball x ε) (x₀:=x)
    (ball_mem_nhds x hε) hM.1 hM.1.measurableSet hFin Subset.rfl hFC
    (fun y hy z hz=>(hDF z y hz hy).differentiableAt.differentiableWithinAt) hD'f
  have hD':HasFDerivAt (wedgeActualPotential M weight t k G)
      (∫y,fderiv ℝ (fun z=>F z y) x∂μ) x:=hD
  have hC:ContinuousOn (fun y=>fderiv ℝ (fun z=>F z y) x) M:=
    hD'f.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy=>⟨mem_ball_self hε,hy⟩)
  have hDI:Integrable (fun y=>fderiv ℝ (fun z=>F z y) x) μ:=by
    have h:=hC.integrableOn_compact (μ:=μ) hM.1
    simpa only[μ,IntegrableOn,surfaceMeasure,Measure.restrict_restrict hM.1.measurableSet,Set.inter_self] using h
  let L := (sphereTangentProjection x).comp
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL (g:V→ℝ) : roundGradient g x=L (fderiv ℝ g x) := by
    change roundProjection x (gradient g x)=sphereTangentProjection x (gradient g x)
    rw [sphereTangentProjection_apply,roundProjection,real_inner_comm x _]
  have hPoint : (fun y=>L (fderiv ℝ (fun z=>F z y) x))=ᵐ[μ]
      (fun y=>G y • roundGradient (wedgeActualGreen weight t k y) x) := by
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    have hOpen : IsOpen {z:V|⟪y,z⟫_ℝ<1} := isOpen_lt (innerSL ℝ y).continuous continuous_const
    have hSite : x∈{z:V|⟪y,z⟫_ℝ<1}:=hSep x (mem_ball_self hε) y hy
    have hC' : ContDiffAt ℝ 1 (wedgeActualGreen weight t k y) x :=
      (wedge_angularGreen_C1 hw ht htπ hI y).contDiffAt (hOpen.mem_nhds hSite)
    have hK:=hC'.differentiableAt_one
    change L (fderiv ℝ (fun z=>G y*wedgeActualGreen weight t k y z) x)=_
    rw [(hK.hasFDerivAt.const_mul (G y)).fderiv,map_smul,hL]
  refine ⟨(L.integrable_comp hDI).congr hPoint,?_⟩
  rw [hL,hD'.fderiv,←L.integral_comp_comm hDI]
  exact integral_congr_ae hPoint

theorem actualProduct_wedge_continuous_tangential_integrable {M:Set V} (hM:Hypersurface M)
    {weight t:ℝ} {k:ℝ→ℝ} (hw:0<weight) (ht:0<t) (htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {G:V→ℝ} (hG:Continuous G) {x:V} (hx:‖x‖=1) (hxM:x∉M) :
    Integrable (fun y=>G y • directSphereTransport y x
      (surfaceGradient M (wedgeActualGreen weight t k x) y)) (surfaceMeasure M) := by
  obtain ⟨J,hJ,hJc,hEq⟩:=wedge_kernel_extension hM hw ht htπ hI x hx hxM
  let P := surfaceGradient M (wedgeActualGreen weight t k x)
  have hGrad (y:V) (hy:y∈M) : surfaceGradient M J y=P y := by
    unfold P surfaceGradient gradient
    rw [(hEq y hy).fderiv_eq]
    rfl
  have hP : ContinuousOn P M := (continuousOn_surfaceGradient hM.2.2.2.1 hJ).congr (fun y hy=>(hGrad y hy).symm)
  have hZero (y:V) (hy:y∈M) (hs:⟪x,y⟫_ℝ<0) : P y=0 := by
    have h : fderiv ℝ (wedgeActualGreen weight t k x) y=0 :=
      (wedgeActualGreen_zero_germ (n:=n) (weight:=weight) (k:=k) htπ hs).fderiv_eq.trans
        (hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) y).fderiv
    simp [P,surfaceGradient,gradient,h]
  let E (y:V):V:=G y • (P y-(⟪x,P y⟫_ℝ/wedgeTransportDenom ⟪x,y⟫_ℝ) • (x+y))
  have hE : ContinuousOn E M := hG.continuousOn.smul
    (hP.sub (((continuousOn_const.inner hP).div
      (wedgeTransportDenom_smooth.continuous.comp (innerSL ℝ x).continuous).continuousOn
        (fun y _=>(wedgeTransportDenom_pos _).ne')).smul (continuousOn_const.add continuousOn_id)))
  have he : ContinuousOn (fun y=>G y • directSphereTransport y x (P y)) M := by
    apply hE.congr
    intro y hy
    by_cases hpos:0≤⟪x,y⟫_ℝ
    · have hle:=real_inner_le_norm x y
      rw [hx,hM.2.2.1 y hy,one_mul] at hle
      have hB:⟪x,y⟫_ℝ∈closedBall (1/2:ℝ) (3/4:ℝ):=by
        rw [mem_closedBall,Real.dist_eq,abs_le]
        exact ⟨by linarith,by linarith⟩
      simp [E,directSphereTransport,wedgeTransportDenom,wedgeTransportBump.one_of_mem_closedBall hB]
    · simp [E,directSphereTransport,hZero y hy (lt_of_not_ge hpos)]
  letI : IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have h:=he.integrableOn_compact (μ:=surfaceMeasure M) hM.1
  simpa only [IntegrableOn,surfaceMeasure,Measure.restrict_restrict hM.1.measurableSet,Set.inter_self] using h

theorem actualProduct_wedge_continuous_split {M:Set V} (hM:Hypersurface M) {c:Round n→Bool}
    (hc:GlobalSides (wall M) c)
    {weight t:ℝ} {k:ℝ→ℝ} (hw:0<weight) (ht:0<t) (htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {G:V→ℝ} (hG:Continuous G) {x:V} (hx:‖x‖=1) (hxM:x∉M) :
    Integrable (fun y=>(G y*wedgeNormalCoefficient weight t k x y (outwardSphereNormal M c y)) •
      directSphereTransport y x (outwardSphereNormal M c y)) (surfaceMeasure M) ∧
    roundGradient (wedgeActualPotential M weight t k G) x=
      -wedgeActualTangential M weight t k G x+wedgeActualNormal M c weight t k G x := by
  let A (y:V):V:=G y • directSphereTransport y x (surfaceGradient M (wedgeActualGreen weight t k x) y)
  let B (y:V):V:=(G y*wedgeNormalCoefficient weight t k x y (outwardSphereNormal M c y)) •
    directSphereTransport y x (outwardSphereNormal M c y)
  let C (y:V):V:=G y • roundGradient (wedgeActualGreen weight t k y) x
  let μ:=surfaceMeasure M
  have hA:Integrable A μ:=actualProduct_wedge_continuous_tangential_integrable hM hw ht htπ hI hG hx hxM
  have hC:=actualProduct_wedge_continuous_gradient hM hw ht htπ hI hG hx hxM
  have he:C=ᵐ[μ] fun y=>-A y+B y := by
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    unfold C A B
    rw [wedge_actual_gradient_split hM hc hw ht htπ hI hx hxM hy,smul_add,smul_neg,smul_smul]
  have he' : (fun y=>C y+A y)=ᵐ[μ] B := by
    filter_upwards [he] with y hy
    rw [hy]
    abel
  have hB:Integrable B μ:=(hC.1.add hA).congr he'
  refine ⟨hB,?_⟩
  rw [hC.2]
  change (∫ y,C y∂μ)=-(∫ y,A y∂μ)+(∫ y,B y∂μ)
  rw [integral_congr_ae he]
  calc
    _=(∫ y,(-A) y∂μ)+(∫ y,B y∂μ):=integral_add hA.neg hB
    _=_:=by simp_rw [Pi.neg_apply,integral_neg]


end YauGap.Hodge
