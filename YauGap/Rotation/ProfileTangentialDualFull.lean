module
public import YauGap.Rotation.ProfileTangentialDualPrimalSequence

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling YauGap.Normalization
open scoped Topology ContDiff InnerProductSpace ENNReal Classical
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

def profileFullPrimalScaled (M P:Set V)(c weight t:ℝ)(k:ℝ→ℝ)(W:V→V)(x:V):V:=
  ∫ y,wedgeActualGreen weight t k x y•profileTangentialTransport x y (W y)
    ∂(ENNReal.ofReal c•surfaceMeasure M).restrict P

theorem profileFullPrimalScaled_split {M P:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c weight t δ D κ:ℝ}{k:ℝ→ℝ}(hc:0<c)(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hκ:0≤κ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {W:V→V}(hW:ContinuousOn W M){x:V}(hx:‖x‖=1)
    (hRow:∀s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    profileFullPrimalScaled M P c weight t k W x=
      profileNearPrimalScaled M P c weight t δ k W x+profileFarPrimalScaled M P c weight t δ k W x:=by
  let μ:Measure V:=(surfaceMeasure M).restrict P
  let K:=wedgeActualGreen weight t k x
  let J(y:V):ℝ:=profileFarCutoff δ ⟪x,y⟫_ℝ
  let T(y:V):V:=profileTangentialTransport x y (W y)
  have hKI:Integrable K μ:=surface_divergence_kernel_integrable hM hn hw ht htπ hD hκ hI hK x hx hRow
  have hTc:ContinuousOn T M:=profileTangentialTransport_continuousOn x hW
  have hJc:Continuous J:=(profileFarCutoff_smooth δ).continuous.comp (innerSL ℝ x).continuous
  have hMI (Y:V→V)(hY:ContinuousOn Y M):Integrable (fun y=>K y•Y y) μ:=by
    obtain ⟨C,hC⟩:=(hM.1.image_of_continuousOn hY.norm).bddAbove
    apply Integrable.mono' (hKI.norm.const_mul (max 0 C))
      (hKI.aestronglyMeasurable.smul ((hY.aestronglyMeasurable hM.1.measurableSet).mono_measure Measure.restrict_le_self))
    filter_upwards [ae_restrict_of_ae (s:=P) (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)] with y hy
    change ‖K y•Y y‖≤max 0 C*‖K y‖
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC ⟨y,hy,rfl⟩).trans (le_max_right _ _)) (norm_nonneg _)
  have hi:=hMI _ ((continuous_const (y:=(1:ℝ))).sub hJc |>.continuousOn |>.smul hTc)
  have hj:=hMI _ (hJc.continuousOn.smul hTc)
  unfold profileFullPrimalScaled profileNearPrimalScaled profileFarPrimalScaled
  rw [Measure.restrict_smul,integral_smul_measure,integral_smul_measure,integral_smul_measure,←smul_add]
  congr 1
  change (∫ y,K y•T y∂μ)=
    (∫ y,((1-J y)*K y)•T y∂μ)+(∫ y,profileFarAngle n weight t δ k ⟪x,y⟫_ℝ•T y∂μ)
  simp only [profileFarAngle,wedgeAngleScalar]
  change (∫ y,K y•T y∂μ)= (∫ y,((1-J y)*K y)•T y∂μ)+(∫ y,(J y*K y)•T y∂μ)
  simp_rw [mul_comm _ (K _),mul_smul]
  change Integrable (fun y=>K y•((1-J y)•T y)) μ at hi
  change Integrable (fun y=>K y•(J y•T y)) μ at hj
  rw [←integral_add hi hj]
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by dsimp only; rw [←smul_add,←add_smul,sub_add_cancel,one_smul]

/-- Far primal support restriction does not change the signed integral
when its actual density vanishes off the prescribed patch. -/
theorem profileFarPrimalScaled_restrict {M P:Set V}
    {c weight t δ:ℝ}{k:ℝ→ℝ}{W:V→V}(hM:Hypersurface M)
    (hSupp:∀ y∈M,y∉P→W y=0):
    profileFarPrimalScaled M P c weight t δ k W=profileFarPrimalScaled M univ c weight t δ k W:=by
  funext x
  unfold profileFarPrimalScaled
  rw [Measure.restrict_univ,setIntegral_eq_integral_of_ae_compl_eq_zero]
  have hMe:∀ᵐ y∂(ENNReal.ofReal c•surfaceMeasure M),y∈M:=
    Measure.ae_smul_measure (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet) _
  filter_upwards [hMe] with y hy hP
  simp [profileTangentialTransport,hSupp y hy hP]

theorem profileFullPrimalScaled_near_at_radius {M P:Set V}(hM:Hypersurface M)
    {c weight t:ℝ}{k:ℝ→ℝ}(ht:0<t)(htπ:t≤π/2)(W:V→V){x:V}(hx:‖x‖=1):
    profileFullPrimalScaled M P c weight t k W x=
      profileNearPrimalScaled M P c weight t t k W x:=by
  unfold profileFullPrimalScaled profileNearPrimalScaled
  apply integral_congr_ae
  have hMe:∀ᵐ y∂(ENNReal.ofReal c•surfaceMeasure M).restrict P,y∈M:=
    ae_restrict_of_ae (Measure.ae_smul_measure (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet) _)
  filter_upwards [hMe] with y hy
  by_cases h:Real.arccos ⟪x,y⟫_ℝ<t
  · have hC:=profileFar_chord_sq hx (hM.2.2.1 y hy)
    have hCh:=profileFar_chord_le_angle hx (hM.2.2.1 y hy)
    have hB:1-⟪x,y⟫_ℝ≤t^2:=by
      nlinarith only [hC,pow_le_pow_left₀ (dist_nonneg : 0≤dist x y) (hCh.trans h.le) 2,sq_nonneg t]
    rw [profileFarCutoff_zero ht hB,sub_zero,one_mul]
  · have hh:wedgeActualGreen weight t k x y=0:=radialCompactGreen_outer n weight t k (le_of_not_gt h)
    rw [hh,mul_zero,zero_smul]
end YauGap.Rotation
