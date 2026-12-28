module
public import YauGap.Rotation.ProfileTangentialDualLipFullSequence
public import YauGap.Limit.ActualCompactLipPointwise
public import YauGap.Hodge.ActualProductTestSphereExtension
public import YauGap.Sampling.ActualSpatialCutoffFamilyEnergy

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure Real
open scoped ContDiff ENNReal Topology InnerProductSpace NNReal Classical
namespace YauGap.Rotation
open Geometry Hodge YauGap.Limit YauGap.Sampling YauGap.Harmonic YauGap.Separation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem profileTransport_integrable_bounded {M P:Set V}(hM:Hypersurface M)
    {K:V→ℝ}(hKI:Integrable K ((surfaceMeasure M).restrict P))
    {x:V}(hx:‖x‖=1){d:V→V}(hd:Measurable d)
    {D₀:ℝ}(hD₀:0≤D₀)(hdB:∀ᵐ y∂surfaceMeasure M,‖d y‖≤D₀):
    Integrable (fun y=>K y•profileTangentialTransport x y (d y)) ((surfaceMeasure M).restrict P):=by
  let ν:Measure V:=(surfaceMeasure M).restrict P
  let B(y:V):V:=profileTangentialTransport x y (d y)
  have hBm:Measurable B:=by
    unfold B profileTangentialTransport
    exact hd.sub (((measurable_const.inner hd).div
      (wedgeTransportDenom_smooth.continuous.measurable.comp (measurable_const.inner measurable_id))).smul
      (measurable_const.add measurable_id))
  change Integrable (fun y=>K y•B y) ν
  obtain ⟨C,hC⟩:=(hM.1.image_of_continuousOn
    (((continuous_const.add continuous_id).continuousOn : ContinuousOn (fun y=>x+y) M).norm)).bddAbove
  obtain ⟨E,hE⟩:=(hM.1.image_of_continuousOn
    ((wedgeTransportDenom_smooth.continuous.comp (innerSL ℝ x).continuous).inv₀ (fun y=>(wedgeTransportDenom_pos _).ne')).continuousOn.norm).bddAbove
  apply Integrable.mono' (hKI.norm.const_mul (D₀+D₀*max 0 E*max 0 C))
    (hKI.aestronglyMeasurable.smul hBm.aestronglyMeasurable)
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

theorem profileFullPrimalScaled_add_bounded {M P:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c weight t D κ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hκ:0≤κ)(hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {W W':V→V}(hW:Measurable W)(hW':Measurable W')
    {B B':ℝ}(hB:0≤B)(hB':0≤B')
    (hWB:∀ᵐ y∂surfaceMeasure M,‖W y‖≤B)(hWB':∀ᵐ y∂surfaceMeasure M,‖W' y‖≤B')
    {x:V}(hx:‖x‖=1)
    (hRow:∀s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    profileFullPrimalScaled M P c weight t k (fun y=>W y+W' y) x=
      profileFullPrimalScaled M P c weight t k W x+profileFullPrimalScaled M P c weight t k W' x:=by
  let μ:Measure V:=(surfaceMeasure M).restrict P
  let K:=wedgeActualGreen weight t k x
  have hKI:Integrable K μ:=surface_divergence_kernel_integrable hM hn hw ht htπ hD hκ hI hK x hx hRow
  have hi:=profileTransport_integrable_bounded hM hKI hx hW hB hWB
  have hj:=profileTransport_integrable_bounded hM hKI hx hW' hB' hWB'
  unfold profileFullPrimalScaled
  rw [Measure.restrict_smul,integral_smul_measure,integral_smul_measure,integral_smul_measure,←smul_add]
  congr 1
  change (∫ y,K y•profileTangentialTransport x y (W y+W' y)∂μ)=_
  rw [←integral_add hi hj]
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by
    dsimp [profileTangentialTransport]
    rw [inner_add_right,add_div,add_smul,smul_sub,smul_sub,smul_sub,smul_add,smul_add]
    abel

/-- Genuine product on the actual wall: the nonsmooth cutoff is
differentiated tangentially in its chart, not in the ambient space. -/
theorem profileLip_intrinsic_product {M:Set V}(hM:Hypersurface M)
    {χ f:V→ℝ}{L:ℝ≥0}(hχ:LipschitzOnWith L χ (unitSphere n))(hf:ContDiff ℝ ∞ f)
    {Φ:ℝ→ℝ}(hΦ:ContDiff ℝ ∞ Φ):
    intrinsicTraceGradient M (fun y=>χ y*Φ (f y))=ᵐ[surfaceMeasure M]
      fun y=>Φ (f y)•intrinsicTraceGradient M χ y+(χ y*deriv Φ (f y))•surfaceGradient M f y:=by
  obtain ⟨g,hg,hEq⟩:=hχ.extend_real
  have hχEq:EqOn χ g M:=fun y hy=>hEq (hM.2.2.1 y hy)
  have hProdEq:EqOn (fun y=>χ y*Φ (f y)) (fun y=>Φ (f y)*g y) M:=by
    intro y hy;dsimp only;rw [hχEq hy,mul_comm]
  have hI:=actualSpatial_intrinsic_mul_ae hM (hΦ.comp hf) hg
  have hEq' :=intrinsicTraceGradient_congr_on hM hχEq
  rw [intrinsicTraceGradient_congr_on hM hProdEq]
  filter_upwards [hI,ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy hyM
  dsimp only [Function.comp_apply] at hy
  rw [hy,←hEq',←hχEq hyM,actualSpatial_intrinsic_smooth_eq hM (hΦ.comp hf) hyM]
  have hh:=profileTangential_derivative_split (M:=M) (χ:=fun _=>1) contDiff_const (hf.of_le (by simp)) (hΦ.of_le (by simp)) y
  simp only [one_mul,one_smul] at hh
  have h0:surfaceGradient M (fun _=>1) y=0:=by unfold surfaceGradient gradient;rw [fderiv_fun_const,map_zero,map_zero]
  rw [h0,smul_zero,zero_add] at hh
  change _+χ y•surfaceGradient M (fun z=>Φ (f z)) y=_
  rw [hh,smul_smul]

end YauGap.Rotation
