module
public import YauGap.Rotation.ProfileTangentialDualLipProduct
public import YauGap.Rotation.AngularGlobalLipSchur

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure Real
open scoped ContDiff ENNReal Topology InnerProductSpace NNReal Classical
namespace YauGap.Rotation
open Geometry Hodge YauGap.Limit YauGap.Sampling YauGap.Harmonic YauGap.Separation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem profileIntrinsic_sphereLip_bound {M:Set V}(hM:Hypersurface M)
    {χ:V→ℝ}{L:ℝ≥0}(hχ:LipschitzOnWith L χ (unitSphere n)) (y:V)(hy:y∈M):
    ‖intrinsicTraceGradient M χ y‖≤(L:ℝ):=by
  obtain ⟨g,hg,hEq⟩:=hχ.extend_real
  have he:EqOn χ g M:=fun x hx=>hEq (hM.2.2.1 x hx)
  rw [intrinsicTraceGradient_congr_on hM he]
  exact intrinsicTraceGradient_lipschitz_bound hM hg y

theorem profileSurfaceGradient_measurable {M:Set V}(hM:Hypersurface M)
    {f:V→ℝ}(hf:ContDiff ℝ 1 f):Measurable (surfaceGradient M f):=by
  have h:Measurable (gradient f):=by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ V).symm.continuous.measurable.comp (hf.continuous_fderiv (by simp)).measurable
  exact (surfaceTangent_joint_measurable_projDist hM).comp (measurable_id.prodMk h)

theorem profileFullPrimalScaled_congr_ae {M P:Set V}{c weight t:ℝ}{k:ℝ→ℝ}{W W':V→V}
    (he:W=ᵐ[surfaceMeasure M] W'):
    profileFullPrimalScaled M P c weight t k W=profileFullPrimalScaled M P c weight t k W':=by
  funext x
  unfold profileFullPrimalScaled
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s:=P) (Measure.ae_smul_measure he (ENNReal.ofReal c))] with y hy
  rw [hy]

/-- True measurable bounded product source fields; constants are
fixed-configuration and never enter the leading uniform estimate. -/
theorem profileLip_fields_bounded {M:Set V}(hM:Hypersurface M)
    {χ f:V→ℝ}{L:ℝ≥0}(hχ:LipschitzOnWith L χ (unitSphere n))(hχm:Measurable χ)
    (hf:ContDiff ℝ ∞ f){Φ:ℝ→ℝ}(hΦ:ContDiff ℝ ∞ Φ):
    let U(y:V):V:=Φ (f y)•intrinsicTraceGradient M χ y
    let W(y:V):V:=(χ y*deriv Φ (f y))•surfaceGradient M f y
    (Measurable U∧∃B:ℝ,0≤B∧∀ᵐ y∂surfaceMeasure M,‖U y‖≤B)∧
    (Measurable W∧∃B:ℝ,0≤B∧∀ᵐ y∂surfaceMeasure M,‖W y‖≤B):=by
  let U(y:V):V:=Φ (f y)•intrinsicTraceGradient M χ y
  let W(y:V):V:=(χ y*deriv Φ (f y))•surfaceGradient M f y
  have hχc:ContinuousOn χ M:=hχ.continuousOn.mono (fun y hy=>hM.2.2.1 y hy)
  have hUm:Measurable U:=(hΦ.continuous.measurable.comp hf.continuous.measurable).smul
    (intrinsicTraceGradient_measurable hM χ)
  have hWm:Measurable W:=(hχm.mul ((measurable_deriv Φ).comp hf.continuous.measurable)).smul
    (profileSurfaceGradient_measurable hM (hf.of_le (by simp)))
  have hWc:ContinuousOn W M:=(hχc.mul ((hΦ.continuous_deriv (by simp)).comp hf.continuous).continuousOn).smul
    (continuousOn_surfaceGradient hM.2.2.2.1 (hf.of_le (by simp)))
  obtain ⟨B,hB⟩:=hM.1.exists_bound_of_continuousOn ((hΦ.continuous.comp hf.continuous).continuousOn)
  obtain ⟨B',hB'⟩:=hM.1.exists_bound_of_continuousOn hWc
  let B₀:=max 0 B*(L:ℝ)
  let B₁:=max 0 B'
  refine ⟨⟨hUm,B₀,by dsimp[B₀];positivity,?_⟩,⟨hWm,B₁,le_max_left _ _,?_⟩⟩
  · filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    change ‖U y‖≤B₀
    unfold U
    rw [norm_smul]
    exact mul_le_mul ((hB y hy).trans (le_max_right _ _)) (profileIntrinsic_sphereLip_bound hM hχ y hy) (norm_nonneg _) (le_max_left _ _)
  · filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    exact (hB' y hy).trans (le_max_right _ _)

/-- Literal Lip source decomposition with its actual intrinsic derivative. -/
theorem profileLipTangentScaled_decomposition {M P:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c weight t D κ:ℝ}{k:ℝ→ℝ}(hc:0<c)(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hκ:0≤κ)(hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {χ f:V→ℝ}{L:ℝ≥0}(hχ:LipschitzOnWith L χ (unitSphere n))(hχm:Measurable χ)
    (hχ0:∀y,0≤χ y)(hf:ContDiff ℝ ∞ f){Φ:ℝ→ℝ}(hΦ:ContDiff ℝ ∞ Φ)
    {x:V}(hx:‖x‖=1)(hP:MeasurableSet P)
    (hSupport:∀y∈M,y∉P→χ y=0)
    (hRow:∀s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    let G(y:V):ℝ:=χ y*Φ (f y)
    c•actualCompactLipTangent M weight t k G (intrinsicTraceGradient M G) x=
      profileZeroPrimalScaled M P c weight t k G x-
        (profileFullPrimalScaled M P c weight t k (fun y=>Φ (f y)•intrinsicTraceGradient M χ y) x+
        profileFullPrimalScaled M P c weight t k (fun y=>(χ y*deriv Φ (f y))•surfaceGradient M f y) x):=by
  dsimp only
  let G(y:V):ℝ:=χ y*Φ (f y)
  let U(y:V):V:=Φ (f y)•intrinsicTraceGradient M χ y
  let W(y:V):V:=(χ y*deriv Φ (f y))•surfaceGradient M f y
  have hχc:ContinuousOn χ M:=hχ.continuousOn.mono (fun y hy=>hM.2.2.1 y hy)
  have hG:ContinuousOn G M:=hχc.mul (hΦ.continuous.comp hf.continuous).continuousOn
  have hSplit:intrinsicTraceGradient M G=ᵐ[surfaceMeasure M] (fun y=>U y+W y):=profileLip_intrinsic_product hM hχ hf hΦ
  have hGS:∀ᵐ y∂surfaceMeasure M,y∉P→G y=0∧intrinsicTraceGradient M G y=0:=by
    filter_upwards [hSplit,ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy hyM hyP
    have hz:=hSupport y hyM hyP
    have hd0:intrinsicTraceGradient M χ y=0:=actualSpatial_intrinsic_zero hM hχ0 hz
    rw [hy]
    simp [G,U,W,hz,hd0]
  obtain ⟨⟨hUm,B₀,hB₀,hUB⟩,⟨hWm,B₁,hB₁,hWB⟩⟩:=profileLip_fields_bounded hM hχ hχm hf hΦ
  have hdB:∀ᵐ y∂surfaceMeasure M,‖intrinsicTraceGradient M G y‖≤B₀+B₁:=by
    filter_upwards [hSplit,hUB,hWB] with y hy hu hw
    rw [hy]
    exact (norm_add_le _ _).trans (add_le_add hu hw)
  have he:=actualCompactLipTangent_exact_signed hM hn hw ht htπ hD hκ hI hK x hx hG
    (intrinsicTraceGradient_measurable hM G) (add_nonneg hB₀ hB₁) hdB hP hGS hRow
  rw [he,smul_sub]
  have hA:profileZeroPrimalScaled M P c weight t k G x=
      c•(∫ y,wedgeActualGreen weight t k x y•(G y•profileTangentialZero M x y)∂(surfaceMeasure M).restrict P):=by
    rw [profileZeroPrimalScaled_eq M P hc.le];rfl
  have hB':profileFullPrimalScaled M P c weight t k (intrinsicTraceGradient M G) x=
      c•(∫ y,wedgeActualGreen weight t k x y•profileTangentialTransport x y (intrinsicTraceGradient M G y)∂(surfaceMeasure M).restrict P):=by
    unfold profileFullPrimalScaled
    rw [Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal hc.le]
  change _=profileZeroPrimalScaled M P c weight t k G x-(profileFullPrimalScaled M P c weight t k U x+profileFullPrimalScaled M P c weight t k W x)
  rw [←hA,←hB',profileFullPrimalScaled_congr_ae hSplit,profileFullPrimalScaled_add_bounded hM hn hw ht htπ hD hκ hI hK hUm hWm hB₀ hB₁ hUB hWB hx hRow]

end YauGap.Rotation
