module
public import YauGap.Rotation.ProfileTangentialDualSupport

@[expose] public noncomputable section
set_option maxHeartbeats 350000
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

def profileFarPrimal (M P:Set V)(weight t δ:ℝ)(k:ℝ→ℝ)(W:V→V)(x:V):V:=
  ∫ y,profileFarAngle n weight t δ k ⟪x,y⟫_ℝ • profileTangentialTransport x y (W y) ∂(surfaceMeasure M).restrict P

/-- The actual signed primal and dual truncated kernels are adjoints for
the physical surface restrictions. No positivity replacement is made. -/
theorem profileFar_signed_adjoint {M P Q:Set V}(hM:Hypersurface M)(hP:MeasurableSet P)(hQ:MeasurableSet Q)
    {weight t δ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hδ:0<δ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {W Z:V→V}(hW:ContinuousOn W M)(hZ:ContDiff ℝ 1 Z):
    (∫ x,⟪profileFarPrimal M P weight t δ k W x,Z x⟫_ℝ∂(surfaceMeasure M).restrict Q)=
      ∫ y,⟪W y,profileFarDualTest M Q weight t δ k Z y⟫_ℝ∂(surfaceMeasure M).restrict P:=by
  classical
  let μ:Measure V:=(surfaceMeasure M).restrict P
  let ν:Measure V:=(surfaceMeasure M).restrict Q
  let A(x y:V):V:=profileFarAngle n weight t δ k ⟪x,y⟫_ℝ • profileTangentialTransport x y (W y)
  let B(x y:V):V:=profileFarDualKernel weight t δ k x y (Z x)
  let F(x y:V):ℝ:=⟪W y,B x y⟫_ℝ
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hφ:=profileFarAngle_C1 (n:=n) hw ht htπ hδ hI
  have hD:=wedgeTransportDenom_smooth.continuous
  have hsxy:Continuous (fun p:V×V=>⟪p.1,p.2⟫_ℝ):=continuous_fst.inner continuous_snd
  have hZx:Continuous (fun p:V×V=>Z p.1):=hZ.continuous.comp continuous_fst
  have hCo:Continuous (fun p:V×V=>wedgeTransportCoeff p.1 (Z p.1) p.2):=
    ((hZx.inner continuous_fst).add (hZx.inner continuous_snd)).div (hD.comp hsxy)
      (fun p=>(wedgeTransportDenom_pos _).ne')
  have hB:Continuous (fun p:V×V=>B p.1 p.2):=by
    change Continuous (fun p:V×V=>profileFarAngle n weight t δ k ⟪p.1,p.2⟫_ℝ •
      (Z p.1-wedgeTransportCoeff p.1 (Z p.1) p.2•p.1))
    exact (hφ.continuous.comp hsxy).smul (hZx.sub (hCo.smul continuous_fst))
  have hAE(x:V):ContinuousOn (A x) M:=by
    have hT:ContinuousOn (fun y=>profileTangentialTransport x y (W y)) M:=
      hW.sub (((continuousOn_const.inner hW).div
        (hD.comp (innerSL ℝ x).continuous).continuousOn
        (fun y _=>(wedgeTransportDenom_pos _).ne')).smul (continuousOn_const.add continuousOn_id))
    exact (hφ.continuous.comp (innerSL ℝ x).continuous).continuousOn.smul hT
  have hAI(x:V):Integrable (A x) μ:=by
    have hh:IntegrableOn (A x) M (surfaceMeasure M):=(hAE x).integrableOn_compact hM.1
    have hh':Integrable (A x) (surfaceMeasure M):=by
      simpa only [IntegrableOn,surfaceMeasure,Measure.restrict_restrict hM.1.measurableSet,inter_self] using hh
    exact hh'.restrict
  have hBI(y:V):Integrable (fun x=>B x y) ν:=by
    have hC:ContinuousOn (fun x=>B x y) M:=(hB.comp (continuous_id.prodMk continuous_const)).continuousOn
    have hh:IntegrableOn (fun x=>B x y) M (surfaceMeasure M):=hC.integrableOn_compact hM.1
    have hh':Integrable (fun x=>B x y) (surfaceMeasure M):=by
      simpa only [IntegrableOn,surfaceMeasure,Measure.restrict_restrict hM.1.measurableSet,inter_self] using hh
    exact hh'.restrict
  have hPair(x y:V)(hx:x∈M)(hy:y∈M):⟪A x y,Z x⟫_ℝ=F x y:=by
    by_cases hs:0≤⟪x,y⟫_ℝ
    · have hs1:⟪x,y⟫_ℝ≤1:=by simpa [hM.2.2.1 x hx,hM.2.2.1 y hy] using real_inner_le_norm x y
      unfold A F B profileFarDualKernel
      rw [real_inner_smul_left,real_inner_smul_right,profileTangentialTransport_eq ⟨hs,hs1⟩,
        profileTangentialAdjoint_pair _ _ ⟨hs,hs1⟩]
    · have hA:π/2≤Real.arccos ⟪x,y⟫_ℝ:=by rw [←arccos_zero];exact arccos_le_arccos (le_of_not_ge hs)
      have hz:profileFarAngle n weight t δ k ⟪x,y⟫_ℝ=0:=profileFarAngle_support htπ (htπ.trans hA)
      simp [A,B,F,profileFarDualKernel,hz]
  let W₀:=M.piecewise W 0
  have hW₀:Measurable W₀:=hW.measurable_piecewise continuousOn_const hM.1.measurableSet
  let F₀(p:V×V):ℝ:=⟪W₀ p.2,B p.1 p.2⟫_ℝ
  have hF₀:Measurable F₀:=(hW₀.comp measurable_snd).inner hB.measurable
  have hC:ContinuousOn (fun p:V×V=>F p.1 p.2) (M×ˢM):=
    (hW.comp (continuous_snd.continuousOn : ContinuousOn Prod.snd (M×ˢM)) (fun _ hp=>hp.2)).inner hB.continuousOn
  obtain ⟨C,hCbound⟩:=((hM.1.prod hM.1).image_of_continuousOn hC.norm).bddAbove
  have hMμ:∀ᵐ y∂μ,y∈M:=ae_restrict_of_ae (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)
  have hMν:∀ᵐ x∂ν,x∈M:=ae_restrict_of_ae (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)
  have hMP:∀ᵐ p∂ν.prod μ,p.1∈M∧p.2∈M:=by
    apply (ae_prod_iff_ae_ae ((measurable_fst hM.1.measurableSet).inter
      (measurable_snd hM.1.measurableSet))).mpr
    filter_upwards [hMν] with x hx
    exact hMμ.mono fun y hy=>⟨hx,hy⟩
  have hFI:Integrable (Function.uncurry F) (ν.prod μ):=by
    have hF0I:Integrable F₀ (ν.prod μ):=by
      apply Integrable.mono' (integrable_const (max 0 C)) hF₀.aestronglyMeasurable
      filter_upwards [hMP] with p hp
      change ‖⟪W₀ p.2,B p.1 p.2⟫_ℝ‖≤_
      rw [show W₀ p.2=W p.2 from piecewise_eq_of_mem M W 0 hp.2]
      exact (hCbound ⟨p,hp,rfl⟩).trans (le_max_right _ _)
    apply hF0I.congr
    filter_upwards [hMP] with p hp
    change ⟪W₀ p.2,B p.1 p.2⟫_ℝ=_
    rw [show W₀ p.2=W p.2 from piecewise_eq_of_mem M W 0 hp.2];rfl
  change (∫ x,⟪∫ y,A x y∂μ,Z x⟫_ℝ∂ν)=∫ y,⟪W y,∫ x,B x y∂ν⟫_ℝ∂μ
  calc
    _=∫ x,∫ y,F x y∂μ∂ν:=by
      apply integral_congr_ae
      filter_upwards [hMν] with x hx
      rw [real_inner_comm,←integral_inner (hAI x) (Z x)]
      apply integral_congr_ae
      filter_upwards [hMμ] with y hy
      exact (real_inner_comm _ _).trans (hPair x y hx hy)
    _=∫ y,∫ x,F x y∂ν∂μ:=integral_integral_swap hFI
    _=_:=by
      apply integral_congr_ae
      exact ae_of_all _ fun y=>(integral_inner (hBI y) (W y))

end YauGap.Rotation
