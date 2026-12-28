module
public import YauGap.Rotation.ProfileTangentialDualNorm
public import YauGap.Rotation.ProfileTangentialDualPair

@[expose] public noncomputable section
set_option maxHeartbeats 400000
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem profileTangentialTransport_continuousOn {M:Set V}(x:V){W:V→V}
    (hW:ContinuousOn W M):
    ContinuousOn (fun y=>profileTangentialTransport x y (W y)) M:=
  hW.sub ((((continuousOn_const.inner hW).div
      (wedgeTransportDenom_smooth.continuous.comp (innerSL ℝ x).continuous).continuousOn
      (fun y _=>(wedgeTransportDenom_pos _).ne'))).smul (continuousOn_const.add continuousOn_id))

theorem profileTangentialZero_continuousOn {M:Set V}(hM:Hypersurface M)(x:V):
    ContinuousOn (profileTangentialZero M x) M:=by
  have hz:ContinuousOn (fun y=>surfaceTangent M y x) M:=by
    have hh:ContinuousOn (surfaceGradient M (fun y=>⟪x,y⟫_ℝ)) M:=
      continuousOn_surfaceGradient hM.2.2.2.1 (innerSL ℝ x).contDiff
    have he:(fun y=>surfaceTangent M y x)=surfaceGradient M (fun y=>⟪x,y⟫_ℝ):=
      funext fun y=>(local_surfaceGradient_linear M x y).symm
    rw [he]; exact hh
  have hs:Continuous (fun y=>⟪x,y⟫_ℝ):=(innerSL ℝ x).continuous
  have hd:Continuous (fun y=>wedgeTransportDenom ⟪x,y⟫_ℝ):=wedgeTransportDenom_smooth.continuous.comp hs
  have hdn:∀y:V,wedgeTransportDenom ⟪x,y⟫_ℝ≠0:=fun y=>(wedgeTransportDenom_pos _).ne'
  let s (y:V):ℝ:=⟪x,y⟫_ℝ
  let d (y:V):ℝ:=wedgeTransportDenom (s y)
  let z (y:V):V:=surfaceTangent M y x
  have hA:ContinuousOn (fun y=>(n:ℝ)•y) M:=(show ContinuousOn (fun _:V=>(n:ℝ)) M from continuousOn_const).smul continuousOn_id
  have hB:ContinuousOn (fun y=>((n:ℝ)*s y/d y)•(x+y)) M:=
    (((continuous_const.mul hs).div hd hdn).continuousOn).smul (continuousOn_const.add continuousOn_id)
  have hC:ContinuousOn (fun y=>(1/d y)•z y) M:=
    ((continuous_const.div hd hdn).continuousOn).smul hz
  have hE:ContinuousOn (fun y=>(⟪x,z y⟫_ℝ/d y^2)•(x+y)) M:=
    (((continuousOn_const.inner hz).div (hd.pow 2).continuousOn
      (fun y _=>pow_ne_zero _ (hdn y)))).smul (continuousOn_const.add continuousOn_id)
  change ContinuousOn (fun y=>(n:ℝ)•y-((n:ℝ)*s y/d y)•(x+y)+(1/d y)•z y-
      (⟪x,z y⟫_ℝ/d y^2)•(x+y)) M
  exact ((hA.sub hB).add hC).sub hE

/-- If the actual compact Green is locally integrable, its tangent
IBP limit is exactly the vector density minus the signed derivative
kernel, not just an inequality on a substitute. -/
theorem surfaceKernelTangentLimit_exact_signed {M P:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t D κ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hκ:0≤κ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (x:V)(hx:‖x‖=1){G:V→ℝ}(hG:ContDiff ℝ 1 G)(hP:MeasurableSet P)
    (hSupport:∀ y∈M,y∉P→G y=0∧surfaceGradient M G y=0)
    (hRow:∀ s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    surfaceKernelTangentLimit M weight t k G x=
      (∫ y,wedgeActualGreen weight t k x y • (G y•profileTangentialZero M x y)∂(surfaceMeasure M).restrict P)-
      ∫ y,wedgeActualGreen weight t k x y • profileTangentialTransport x y (surfaceGradient M G y)
        ∂(surfaceMeasure M).restrict P:=by
  let μ:=surfaceMeasure M
  let ν:=μ.restrict P
  let K:=wedgeActualGreen weight t k x
  let A (y:V):V:=G y•profileTangentialZero M x y
  let B (y:V):V:=profileTangentialTransport x y (surfaceGradient M G y)
  have hKint:Integrable K ν:=surface_divergence_kernel_integrable hM hn hw ht htπ hD hκ hI hK x hx hRow
  have hAc:ContinuousOn A M:=hG.continuous.continuousOn.smul (profileTangentialZero_continuousOn hM x)
  have hBc:ContinuousOn B M:=profileTangentialTransport_continuousOn x (continuousOn_surfaceGradient hM.2.2.2.1 hG)
  have hMI (Y:V→V)(hY:ContinuousOn Y M):Integrable (fun y=>K y•Y y) ν:=by
    obtain ⟨C,hC⟩:=(hM.1.image_of_continuousOn hY.norm).bddAbove
    apply Integrable.mono' (hKint.norm.const_mul (max 0 C))
      (hKint.aestronglyMeasurable.smul ((hY.aestronglyMeasurable hM.1.measurableSet).mono_measure Measure.restrict_le_self))
    filter_upwards [ae_restrict_of_ae (s:=P) (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)] with y hy
    change ‖K y•Y y‖≤max 0 C*‖K y‖
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC ⟨y,hy,rfl⟩).trans (le_max_right _ _)) (norm_nonneg _)
  have hAi:=hMI A hAc
  have hBi:=hMI B hBc
  have he (v:V): (∫ y,K y*surfaceKernelRemainder M x v G y∂μ)=
      ∫ y,⟪K y•(A y-B y),v⟫_ℝ∂ν:=by
    have hR:(∫ y,K y*surfaceKernelRemainder M x v G y∂μ)=
        ∫ y,K y*surfaceKernelRemainder M x v G y∂ν:=by
      rw [←setIntegral_eq_integral_of_ae_compl_eq_zero]
      filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy hyP
      simp [surfaceKernelRemainder_off_support x v hG (hSupport y hy hyP).1 (hSupport y hy hyP).2]
    rw [hR]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s:=P) (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)] with y hy
    by_cases hs:0≤⟪x,y⟫_ℝ
    · have hs1:⟪x,y⟫_ℝ≤1:=by simpa [hx,hM.2.2.1 y hy] using real_inner_le_norm x y
      rw [profileTangentialZero_pair hM hy v ⟨hs,hs1⟩ hG,real_inner_smul_left]
    · have hA:π/2≤Real.arccos ⟪x,y⟫_ℝ:=by rw [←arccos_zero];exact arccos_le_arccos (le_of_not_ge hs)
      have hz:K y=0:=radialCompactGreen_outer n weight t k (htπ.trans hA)
      simp [hz]
  have hDiff:Integrable (fun y=>K y•(A y-B y)) ν:=by
    simp_rw [smul_sub]
    exact hAi.sub hBi
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  unfold surfaceKernelTangentLimit
  change (∑ i,(∫ y,K y*surfaceKernelRemainder M x (e i) G y∂μ)•e i)=_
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
