module
public import YauGap.Rotation.SurfaceDivergenceLimit

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem surfaceKernelRegularized_vector_integrable {M:Set V}(hM:Hypersurface M)
    (x:V)(hx:‖x‖=1){J G:V→ℝ}(hJ:ContDiff ℝ 1 J)(hG:ContDiff ℝ 1 G)
    (hSupp:∀ y∈M,⟪x,y⟫_ℝ<0→J y=0∧fderiv ℝ J y=0):
    Integrable (fun y=>G y • directSphereTransport y x (surfaceGradient M J y)) (surfaceMeasure M):=by
  let E (y:V):V:=G y • (surfaceGradient M J y-
        (⟪x,surfaceGradient M J y⟫_ℝ/wedgeTransportDenom ⟪x,y⟫_ℝ) • (x+y))
  have hA:=continuousOn_surfaceGradient hM.2.2.2.1 hJ
  have hB:ContinuousOn (fun y=>⟪x,surfaceGradient M J y⟫_ℝ/wedgeTransportDenom ⟪x,y⟫_ℝ) M :=
    (continuousOn_const.inner hA).div
      (wedgeTransportDenom_smooth.continuous.comp (innerSL ℝ x).continuous).continuousOn
      (fun y _=>(wedgeTransportDenom_pos _).ne')
  have hE:ContinuousOn E M:=hG.continuous.continuousOn.smul
    (hA.sub (hB.smul (continuousOn_const.add continuousOn_id)))
  have hD:ContinuousOn (fun y=>G y • directSphereTransport y x (surfaceGradient M J y)) M:=by
    apply hE.congr
    intro y hy
    by_cases hpos:0≤⟪x,y⟫_ℝ
    · have hle:=real_inner_le_norm x y
      rw [hx,hM.2.2.1 y hy,one_mul] at hle
      have hB:⟪x,y⟫_ℝ∈closedBall (1/2:ℝ) (3/4:ℝ):=by
        rw [mem_closedBall,Real.dist_eq,abs_le]
        exact ⟨by linarith,by linarith⟩
      simp [E,directSphereTransport,wedgeTransportDenom,wedgeTransportBump.one_of_mem_closedBall hB]
    · have hz:surfaceGradient M J y=0:=by
        simp [surfaceGradient,gradient,(hSupp y hy (lt_of_not_ge hpos)).2]
      simp [E,directSphereTransport,hz]
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hh:=hD.integrableOn_compact (μ:=surfaceMeasure M) hM.1
  simpa only [IntegrableOn,surfaceMeasure,Measure.restrict_restrict hM.1.measurableSet,inter_self] using hh

/-- Canonical vector representing the true distributional tangential part at
the surface pole. Its finite coordinates are the integrated-by-parts
remainders, not a definition by an unproved norm bound. -/
def surfaceKernelTangentLimit (M:Set V)(weight t:ℝ)(k:ℝ→ℝ)(G:V→ℝ)(x:V):V:=
  ∑ i:Fin (n+2),(∫ y,wedgeActualGreen weight t k x y*surfaceKernelRemainder
    M x (coordinateVector i) G y∂surfaceMeasure M) • coordinateVector i

theorem surfaceKernelRegularized_vector_limit {M P:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t D κ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hD:0≤D)(hκ:0≤κ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (x:V)(hx:‖x‖=1){G:V→ℝ}(hG:ContDiff ℝ 1 G)(hP:MeasurableSet P)
    (hSupport:∀ y∈M,y∉P→G y=0∧surfaceGradient M G y=0)
    (hRow:∀ s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    Tendsto (fun j=>∫ y,G y • directSphereTransport y x
      (surfaceGradient M (surfaceKernelRegularized weight t k x j) y)∂surfaceMeasure M) atTop
      (𝓝 (surfaceKernelTangentLimit M weight t k G x)):=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let J:=surfaceKernelRegularized weight t k x
  let U (j:ℕ)(y:V):V:=G y • directSphereTransport y x (surfaceGradient M (J j) y)
  have hu (j:ℕ):Integrable (U j) (surfaceMeasure M):=
    surfaceKernelRegularized_vector_integrable hM x hx
      (surfaceKernelRegularized_C1 hw ht htπ hI x j) hG (fun y _=>surfaceKernelRegularized_support htπ x y j)
  have hE (j:ℕ): (∫ y,U j y∂surfaceMeasure M)=
      ∑ i,(∫ y,⟪U j y,e i⟫_ℝ∂surfaceMeasure M) • e i:=by
    calc
      _=∑ i,⟪e i,∫ y,U j y∂surfaceMeasure M⟫_ℝ • e i:=(e.sum_repr' _).symm
      _=_:=by
        apply Finset.sum_congr rfl; intro i hi
        congr 1
        rw [←integral_inner (hu j)]
        apply integral_congr_ae; exact ae_of_all _ fun y=>real_inner_comm _ _
  change Tendsto (fun j=>∫ y,U j y∂surfaceMeasure M) atTop _
  rw [show (fun j=>∫ y,U j y∂surfaceMeasure M)=_ from funext hE]
  unfold surfaceKernelTangentLimit
  exact tendsto_finsetSum _ (fun i _=>
    (surfaceKernelRegularized_pair_limit hM hn hw ht htπ hD hκ hI hK x (e i) hx hG hP hSupport hRow).smul_const _)

theorem surfaceKernelTangentLimit_bound {M P:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t D κ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hD:0≤D)(hκ:0≤κ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (x:V)(hx:‖x‖=1){G:V→ℝ}(hG:ContDiff ℝ 1 G)(hP:MeasurableSet P)
    (hSupport:∀ y∈M,y∉P→G y=0∧surfaceGradient M G y=0)
    (hRow:∀ s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    ‖surfaceKernelTangentLimit M weight t k G x‖≤
      (3*(n:ℝ)+7)*∫ y,|wedgeActualGreen weight t k x y| * 
        (|G y|+‖surfaceGradient M G y‖)∂surfaceMeasure M:=by
  let μ:=surfaceMeasure M
  let K:=wedgeActualGreen weight t k x
  let B (y:V):ℝ:=|G y|+‖surfaceGradient M G y‖
  let J:=surfaceKernelRegularized weight t k x
  let ν:=μ.restrict P
  have hC:ContinuousOn B M:=hG.continuous.abs.continuousOn.add
    (continuousOn_surfaceGradient hM.2.2.2.1 hG).norm
  obtain ⟨A,hA⟩:=(hM.1.image_of_continuousOn hC).bddAbove
  have hB (y:V)(hy:y∈M):‖B y‖≤max 0 A:=by
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [B]; positivity)]
    exact (hA ⟨y,hy,rfl⟩).trans (le_max_right _ _)
  have hB0 (y:V)(hy:y∈M)(hyP:y∉P):B y=0:=by
    simp [B,(hSupport y hy hyP).1,(hSupport y hy hyP).2]
  have hKI:Integrable K ν:=surface_divergence_kernel_integrable hM hn hw ht htπ hD hκ hI hK x hx hRow
  have hmeas:AEStronglyMeasurable B ν:=(hC.aestronglyMeasurable hM.1.measurableSet).mono_measure Measure.restrict_le_self
  have hBI:Integrable (fun y=>|K y| * B y) ν:=by
    apply Integrable.mono' (hKI.norm.const_mul (max 0 A))
      (hKI.abs.aestronglyMeasurable.mul hmeas)
    filter_upwards [ae_restrict_of_ae (s:=P) (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)] with y hy
    change ‖|K y| * B y‖≤max 0 A*‖K y‖
    rw [norm_mul,Real.norm_eq_abs,abs_abs,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (hB y hy) (abs_nonneg _)
  have hRes (F:V→ℝ):(∫ y,|F y| * B y∂μ)=∫ y,|F y| * B y∂ν:=by
    rw [←setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy hyP
    simp [hB0 y hy hyP]
  have hJle (j:ℕ):(∫ y,|J j y| * B y∂μ)≤∫ y,|K y| * B y∂μ:=by
    rw [hRes,hRes]
    apply integral_mono ((surface_integrable_of_continuousOn hM
      ((surfaceKernelRegularized_C1 hw ht htπ hI x j).continuous.abs.continuousOn.mul hC)).restrict) hBI
    intro y
    exact mul_le_mul_of_nonneg_right (surfaceKernelRegularized_abs_le weight t k x y j) (by dsimp [B]; positivity)
  have hbound (j:ℕ):‖∫ y,G y•directSphereTransport y x (surfaceGradient M (J j) y)∂μ‖≤
      (3*(n:ℝ)+7)*∫ y,|K y| * B y∂μ:=
    (wedge_tangential_integral_bound hM x hx (surfaceKernelRegularized_C1 hw ht htπ hI x j)
      (surfaceKernelRegularized_compact weight t k x j) hG
      (fun y _=>surfaceKernelRegularized_support htπ x y j)).trans
      (mul_le_mul_of_nonneg_left (hJle j) (by positivity))
  exact le_of_tendsto (surfaceKernelRegularized_vector_limit hM hn hw ht htπ hD hκ hI hK
    x hx hG hP hSupport hRow).norm (Eventually.of_forall hbound)

end YauGap.Rotation
