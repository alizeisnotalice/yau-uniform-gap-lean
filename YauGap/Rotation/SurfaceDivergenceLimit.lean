module
public import YauGap.Rotation.SurfaceDivergenceRow

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

def surfaceKernelRemainder (M:Set V)(x v:V)(G:V→ℝ)(y:V):ℝ:=
  let a:=wedgeTransportCoeff x v
  (n:ℝ)*G y*⟪v,y⟫_ℝ-⟪surfaceGradient M G y,v⟫_ℝ-
    ((n:ℝ)*(G y*a y)*⟪x,y⟫_ℝ-⟪surfaceGradient M (fun z=>G z*a z) y,x⟫_ℝ)

theorem surfaceKernelRemainder_continuousOn {M:Set V}(hM:Hypersurface M)
    (x v:V){G:V→ℝ}(hG:ContDiff ℝ 1 G):
    ContinuousOn (surfaceKernelRemainder M x v G) M:=by
  let a:=wedgeTransportCoeff x v
  have ha:ContDiff ℝ 1 a:=(wedgeTransportCoeff_smooth x v).of_le (by simp)
  have hGa:ContDiff ℝ 1 (fun z=>G z*a z):=hG.mul ha
  unfold surfaceKernelRemainder
  exact (((continuous_const.mul hG.continuous).mul (innerSL ℝ v).continuous).continuousOn.sub
    ((continuousOn_surfaceGradient hM.2.2.2.1 hG).inner continuousOn_const)).sub
    (((continuous_const.mul hGa.continuous).mul (innerSL ℝ x).continuous).continuousOn.sub
      ((continuousOn_surfaceGradient hM.2.2.2.1 hGa).inner continuousOn_const))

theorem surfaceKernelRemainder_off_support {M:Set V}(x v:V){G:V→ℝ}(hG:ContDiff ℝ 1 G)
    {y:V}(hG0:G y=0)(hd:surfaceGradient M G y=0):
    surfaceKernelRemainder M x v G y=0:=by
  unfold surfaceKernelRemainder
  dsimp only
  rw [local_surfaceGradient_product M _ _ y (hG.differentiable (by simp) y)
    ((wedgeTransportCoeff_smooth x v).differentiable (by simp) y)]
  simp [hG0,hd]

/-- Exact scalar pairing with a C¹ compact kernel, after intrinsic
integration by parts. No separation of the output pole from M is needed. -/
theorem surfaceKernel_pair_regularized {M:Set V}(hM:Hypersurface M)(x v:V)(hx:‖x‖=1)
    {J G:V→ℝ}(hJ:ContDiff ℝ 1 J)(hJc:HasCompactSupport J)(hG:ContDiff ℝ 1 G)
    (hSupp:∀ y∈M,⟪x,y⟫_ℝ<0→J y=0∧fderiv ℝ J y=0):
    (∫ y,⟪G y • directSphereTransport y x (surfaceGradient M J y),v⟫_ℝ∂surfaceMeasure M)=
      ∫ y,J y*surfaceKernelRemainder M x v G y∂surfaceMeasure M:=by
  let μ:=surfaceMeasure M
  let a:=wedgeTransportCoeff x v
  have ha:ContDiff ℝ 1 a:=(wedgeTransportCoeff_smooth x v).of_le (by simp)
  have hGa:ContDiff ℝ 1 (fun z=>G z*a z):=hG.mul ha
  let B (y:V):ℝ:=(n:ℝ)*G y*⟪v,y⟫_ℝ-⟪surfaceGradient M G y,v⟫_ℝ
  let C (y:V):ℝ:=(n:ℝ)*(G y*a y)*⟪x,y⟫_ℝ-
      ⟪surfaceGradient M (fun z=>G z*a z) y,x⟫_ℝ
  have hI (w f:V→ℝ) (hw:ContDiff ℝ 1 w) (hf:ContDiff ℝ 1 f) (b:V) :
      Integrable (fun y=>w y*⟪surfaceGradient M f y,b⟫_ℝ) μ :=
    surface_integrable_of_continuousOn hM (hw.continuous.continuousOn.mul
      ((continuousOn_surfaceGradient hM.2.2.2.1 hf).inner continuousOn_const))
  have hBC : Integrable (fun y=>J y*B y) μ ∧ Integrable (fun y=>J y*C y) μ := by
    constructor
    · exact surface_integrable_of_continuousOn hM (hJ.continuous.continuousOn.mul
        (((continuous_const.mul hG.continuous).mul (innerSL ℝ v).continuous).continuousOn.sub
          ((continuousOn_surfaceGradient hM.2.2.2.1 hG).inner continuousOn_const)))
    · exact surface_integrable_of_continuousOn hM (hJ.continuous.continuousOn.mul
        (((continuous_const.mul hGa.continuous).mul (innerSL ℝ x).continuous).continuousOn.sub
          ((continuousOn_surfaceGradient hM.2.2.2.1 hGa).inner continuousOn_const)))
  have hE:(∫ y,⟪G y • directSphereTransport y x (surfaceGradient M J y),v⟫_ℝ∂μ)=
      (∫ y,G y*⟪surfaceGradient M J y,v⟫_ℝ∂μ)-
        (∫ y,(G y*a y)*⟪surfaceGradient M J y,x⟫_ℝ∂μ):=by
    rw [←integral_sub (hI G J hG hJ v) (hI _ J hGa hJ x)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    by_cases hs:0≤⟪x,y⟫_ℝ
    · have hle:=real_inner_le_norm x y
      rw [hx,hM.2.2.1 y hy,one_mul] at hle
      rw [real_inner_smul_left,wedge_transport_pair_algebra v ⟨hs,hle⟩]
      dsimp [a]; ring
    · have hz:surfaceGradient M J y=0:=by
        simp [surfaceGradient,gradient,(hSupp y hy (lt_of_not_ge hs)).2]
      simp [directSphereTransport,hz]
  rw [hE,wedge_green_weighted_linear hM v hJ hJc hG,
        wedge_green_weighted_linear hM x hJ hJc hGa]
  change (∫ y,J y*B y∂μ)-(∫ y,J y*C y∂μ)=_
  rw [←integral_sub hBC.1 hBC.2]
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by change J y*B y-J y*C y=J y*(B y-C y); ring

theorem surfaceKernelRegularized_pair_limit {M P:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t D κ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hD:0≤D)(hκ:0≤κ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (x v:V)(hx:‖x‖=1){G:V→ℝ}(hG:ContDiff ℝ 1 G)(hP:MeasurableSet P)
    (hSupport:∀ y∈M,y∉P→G y=0∧surfaceGradient M G y=0)
    (hRow:∀ s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    Tendsto (fun j=>∫ y,⟪G y • directSphereTransport y x
      (surfaceGradient M (surfaceKernelRegularized weight t k x j) y),v⟫_ℝ ∂surfaceMeasure M) atTop
      (𝓝 (∫ y,wedgeActualGreen weight t k x y*surfaceKernelRemainder M x v G y∂surfaceMeasure M)):=by
  let μ:=surfaceMeasure M
  let R:=surfaceKernelRemainder M x v G
  let K:=wedgeActualGreen weight t k x
  let J:=surfaceKernelRegularized weight t k x
  have hEq (j:ℕ): (∫ y,⟪G y•directSphereTransport y x (surfaceGradient M (J j) y),v⟫_ℝ∂μ)
      =∫ y,J j y*R y∂μ:=
    surfaceKernel_pair_regularized hM x v hx (surfaceKernelRegularized_C1 hw ht htπ hI x j)
      (surfaceKernelRegularized_compact weight t k x j) hG
      (fun y _=>surfaceKernelRegularized_support htπ x y j)
  have hR0 (y:V)(hy:y∈M)(hyP:y∉P):R y=0:=
    surfaceKernelRemainder_off_support x v hG (hSupport y hy hyP).1 (hSupport y hy hyP).2
  have hC:ContinuousOn R M:=surfaceKernelRemainder_continuousOn hM x v hG
  obtain ⟨A,hA⟩:=(hM.1.image_of_continuousOn hC.norm).bddAbove
  have hB (y:V)(hy:y∈M):‖R y‖≤max 0 A:=(hA ⟨y,hy,rfl⟩).trans (le_max_right _ _)
  have hRes {F:V→ℝ}: (∫ y,F y*R y∂μ)=∫ y,F y*R y∂μ.restrict P:=by
    rw [←setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy hyP
    simp [hR0 y hy hyP]
  change Tendsto (fun j=>∫ y,⟪G y•directSphereTransport y x (surfaceGradient M (J j) y),v⟫_ℝ∂μ) atTop
    (𝓝 (∫ y,K y*R y∂μ))
  rw [show (fun j=>∫ y,⟪G y•directSphereTransport y x (surfaceGradient M (J j) y),v⟫_ℝ∂μ)=
    (fun j=>∫ y,J j y*R y∂μ) from funext hEq]
  simp_rw [hRes]
  let ν:=μ.restrict P
  have hKI:Integrable K ν:=surface_divergence_kernel_integrable hM hn hw ht htπ hD hκ hI hK x hx hRow
  have hmeas:AEStronglyMeasurable R ν:=(hC.aestronglyMeasurable hM.1.measurableSet).mono_measure Measure.restrict_le_self
  apply tendsto_integral_of_dominated_convergence (fun y=>max 0 A*‖K y‖)
  · intro j
    exact (surfaceKernelRegularized_C1 hw ht htπ hI x j).continuous.aestronglyMeasurable.mul hmeas
  · exact hKI.norm.const_mul _
  · intro j
    filter_upwards [ae_restrict_of_ae (s:=P) (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)] with y hy
    rw [norm_mul,mul_comm]
    exact mul_le_mul (hB y hy) (surfaceKernelRegularized_abs_le weight t k x y j)
      (norm_nonneg _) (le_max_left _ _)
  · filter_upwards [ae_restrict_of_ae (s:=P) (surfaceKernelRegularized_ae_tendsto hM (by omega : 0<n) weight t k x hx)] with y hy
    exact hy.mul_const _

end YauGap.Rotation
