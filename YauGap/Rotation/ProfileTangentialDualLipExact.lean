module
public import YauGap.Rotation.ProfileTangentialDualLipFarSequence
public import YauGap.Limit.ActualCompactLipPointwise

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure Real
open scoped ContDiff ENNReal Topology InnerProductSpace Classical
namespace YauGap.Rotation
open Geometry Hodge YauGap.Limit YauGap.Sampling
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem profileLipTangentialZero_pair {M:Set V}(hM:Hypersurface M){x y:V}(hy:y∈M)
    (v:V)(hs:⟪x,y⟫_ℝ∈Icc 0 1)(G:V→ℝ)(d:V→V):
    actualCompactLipRemainder M x v G d y=
      ⟪G y•profileTangentialZero M x y-profileTangentialTransport x y (d y),v⟫_ℝ:=by
  let a:=wedgeTransportCoeff x v
  let s:=⟪x,y⟫_ℝ
  let z:=surfaceTangent M y x
  have ha:=wedgeTransportCoeff_smooth x v
  have hda:⟪surfaceGradient M a y,x⟫_ℝ=
      ((1+s)*⟪v,z⟫_ℝ-(⟪v,x⟫_ℝ+⟪v,y⟫_ℝ)*⟪x,z⟫_ℝ)/(1+s)^2:=by
    rw [wedge_surfaceGradient_pair hM hy]
    exact wedgeTransportCoeff_derivative v z hs
  have hB:⟪x,y⟫_ℝ∈closedBall (1/2:ℝ) (3/4:ℝ):=by
    rw [mem_closedBall,Real.dist_eq,abs_le]
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  unfold actualCompactLipRemainder
  dsimp only
  rw [inner_sub_right,real_inner_smul_right,
    show ⟪surfaceGradient M (wedgeTransportCoeff x v) y,x⟫_ℝ=_ from hda,wedgeTransportCoeff_value v hs]
  simp only [profileTangentialZero,profileTangentialTransport,wedgeTransportDenom,
    wedgeTransportBump.one_of_mem_closedBall hB,one_mul,inner_sub_left,inner_add_left,real_inner_smul_left]
  dsimp[s,z]
  rw [show ⟪v,x⟫_ℝ=⟪x,v⟫_ℝ from real_inner_comm _ _,
    show ⟪v,y⟫_ℝ=⟪y,v⟫_ℝ from real_inner_comm _ _,
    show ⟪v,surfaceTangent M y x⟫_ℝ=⟪surfaceTangent M y x,v⟫_ℝ from real_inner_comm _ _]
  rw [show ⟪d y,x⟫_ℝ=⟪x,d y⟫_ℝ from real_inner_comm _ _]
  field_simp [show 1+⟪x,y⟫_ℝ≠0 by linarith [hs.1]] <;> ring

theorem actualCompactLipTangent_exact_signed {M P:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t D κ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hκ:0≤κ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (x:V)(hx:‖x‖=1){G:V→ℝ}(hG:ContinuousOn G M){d:V→V}(hd:Measurable d)
    {D₀:ℝ}(hD₀:0≤D₀)(hdB:∀ᵐ y∂surfaceMeasure M,‖d y‖≤D₀)(hP:MeasurableSet P)
    (hSupport:∀ᵐ y∂surfaceMeasure M,y∉P→G y=0∧d y=0)
    (hRow:∀ s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    actualCompactLipTangent M weight t k G d x=
      (∫ y,wedgeActualGreen weight t k x y • (G y•profileTangentialZero M x y)∂(surfaceMeasure M).restrict P)-
      ∫ y,wedgeActualGreen weight t k x y • profileTangentialTransport x y (d y)
        ∂(surfaceMeasure M).restrict P:=by
  let μ:=surfaceMeasure M
  let ν:=μ.restrict P
  let K:=wedgeActualGreen weight t k x
  let A (y:V):V:=G y•profileTangentialZero M x y
  let B (y:V):V:=profileTangentialTransport x y (d y)
  have hKint:Integrable K ν:=surface_divergence_kernel_integrable hM hn hw ht htπ hD hκ hI hK x hx hRow
  have hAc:ContinuousOn A M:=hG.smul (profileTangentialZero_continuousOn hM x)
  have hMI (Y:V→V)(hY:ContinuousOn Y M):Integrable (fun y=>K y•Y y) ν:=by
    obtain ⟨C,hC⟩:=(hM.1.image_of_continuousOn hY.norm).bddAbove
    apply Integrable.mono' (hKint.norm.const_mul (max 0 C))
      (hKint.aestronglyMeasurable.smul ((hY.aestronglyMeasurable hM.1.measurableSet).mono_measure Measure.restrict_le_self))
    filter_upwards [ae_restrict_of_ae (s:=P) (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)] with y hy
    change ‖K y•Y y‖≤max 0 C*‖K y‖
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC ⟨y,hy,rfl⟩).trans (le_max_right _ _)) (norm_nonneg _)
  have hAi:=hMI A hAc
  have hBm:Measurable B:=by
    unfold B profileTangentialTransport
    exact hd.sub (((measurable_const.inner hd).div
      (wedgeTransportDenom_smooth.continuous.measurable.comp (measurable_const.inner measurable_id))).smul
      (measurable_const.add measurable_id))
  have hBi:Integrable (fun y=>K y•B y) ν:=by
    obtain ⟨C,hC⟩:=(hM.1.image_of_continuousOn
      (((continuous_const.add continuous_id).continuousOn : ContinuousOn (fun y=>x+y) M).norm)).bddAbove
    obtain ⟨E,hE⟩:=(hM.1.image_of_continuousOn
      ((wedgeTransportDenom_smooth.continuous.comp (innerSL ℝ x).continuous).inv₀ (fun y=>(wedgeTransportDenom_pos _).ne')).continuousOn.norm).bddAbove
    apply Integrable.mono' (hKint.norm.const_mul (D₀+D₀*max 0 E*max 0 C))
      (hKint.aestronglyMeasurable.smul hBm.aestronglyMeasurable)
    filter_upwards [ae_restrict_of_ae (s:=P) hdB,ae_restrict_of_ae (s:=P) (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)] with y hy hMy
    change ‖K y•B y‖≤(D₀+D₀*max 0 E*max 0 C)*‖K y‖
    rw [norm_smul,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold B profileTangentialTransport
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,div_eq_mul_inv,abs_mul,←Real.norm_eq_abs ((wedgeTransportDenom ⟪x,y⟫_ℝ)⁻¹)]
    have hInner:|⟪x,d y⟫_ℝ|≤D₀:= (abs_real_inner_le_norm _ _).trans (by simpa [hx] using hy)
    have h1:‖(wedgeTransportDenom ⟪x,y⟫_ℝ)⁻¹‖≤max 0 E:=(hE ⟨y,hMy,rfl⟩).trans (le_max_right _ _)
    have h2:‖x+y‖≤max 0 C:=(hC ⟨y,hMy,rfl⟩).trans (le_max_right _ _)
    exact add_le_add hy (mul_le_mul (mul_le_mul hInner h1 (norm_nonneg _) hD₀) h2 (norm_nonneg _) (by positivity))
  have he (v:V): (∫ y,K y*actualCompactLipRemainder M x v G d y∂μ)=
      ∫ y,⟪K y•(A y-B y),v⟫_ℝ∂ν:=by
    have hR:(∫ y,K y*actualCompactLipRemainder M x v G d y∂μ)=
        ∫ y,K y*actualCompactLipRemainder M x v G d y∂ν:=by
      rw [←setIntegral_eq_integral_of_ae_compl_eq_zero]
      filter_upwards [hSupport] with y hy hyP
      simp [actualCompactLipRemainder,(hy hyP).1,(hy hyP).2]
    rw [hR]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s:=P) (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)] with y hy
    by_cases hs:0≤⟪x,y⟫_ℝ
    · have hs1:⟪x,y⟫_ℝ≤1:=by simpa [hx,hM.2.2.1 y hy] using real_inner_le_norm x y
      rw [profileLipTangentialZero_pair hM hy v ⟨hs,hs1⟩ G d,real_inner_smul_left]
    · have hA:π/2≤Real.arccos ⟪x,y⟫_ℝ:=by rw [←arccos_zero];exact arccos_le_arccos (le_of_not_ge hs)
      have hz:K y=0:=radialCompactGreen_outer n weight t k (htπ.trans hA)
      simp [hz]
  have hDiff:Integrable (fun y=>K y•(A y-B y)) ν:=by
    simp_rw [smul_sub]
    exact hAi.sub hBi
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  unfold actualCompactLipTangent
  change (∑ i,(∫ y,K y*actualCompactLipRemainder M x (e i) G d y∂μ)•e i)=_
  simp_rw [he]
  have hEq(i:Fin (n+2)):(∫ y,⟪K y•(A y-B y),e i⟫_ℝ∂ν)=
      ⟪e i,∫ y,K y•(A y-B y)∂ν⟫_ℝ:=by
    rw [←integral_inner hDiff (e i)]
    exact integral_congr_ae (ae_of_all _ fun _=>real_inner_comm _ _)
  simp_rw [hEq]
  rw [e.sum_repr']
  change (∫ y,K y•(A y-B y)∂ν)=(∫ y,K y•A y∂ν)-(∫ y,K y•B y∂ν)
  simp_rw [smul_sub]
  exact integral_sub hAi hBi

end YauGap.Rotation
