module
public import YauGap.Rotation.ProfileTangentialDualZeroScaled

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal Classical
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem profileFullPrimalScaled_schur_real {M P Q:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c weight t D κ C:ℝ}{k:ℝ→ℝ}(hc:0<c)(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hκ:0≤κ)(hC:0≤C)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {W:V→V}(hW:ContinuousOn W M)
    (hRow:∀ x s,0<s→s≤2*t→((ENNReal.ofReal c•surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n))
    (hCol:∀ y s,0<s→s≤2*t→((ENNReal.ofReal c•surfaceMeasure M).restrict Q) (ball y s)≤ENNReal.ofReal (C*s^n)):
    Integrable (fun x=>‖profileFullPrimalScaled M P c weight t k W x‖^2) ((ENNReal.ofReal c•surfaceMeasure M).restrict Q) ∧
    (∫ x,‖profileFullPrimalScaled M P c weight t k W x‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict Q)≤
      ((3*D)^2*(4*(2:ℝ)^(n-1)*t)^2*κ*C)*(∫ y,‖W y‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict P):=by
  have hmax:max t (2*t)≤2*t:=max_le (by linarith) le_rfl
  obtain ⟨hi,hb⟩:=profileNearPrimalScaled_schur_real hM hn hc hw ht htπ ht hD hκ hC hI hK hW
    (fun x s hs hst=>hRow x s hs (hst.trans hmax)) hCol
  have hMe:∀ᵐ y∂(ENNReal.ofReal c•surfaceMeasure M).restrict Q,y∈M:=ae_restrict_of_ae
    (Measure.ae_smul_measure (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet) _)
  have he: (fun x=>‖profileNearPrimalScaled M P c weight t t k W x‖^2)=ᵐ[(ENNReal.ofReal c•surfaceMeasure M).restrict Q]
      (fun x=>‖profileFullPrimalScaled M P c weight t k W x‖^2):=by
    filter_upwards [hMe] with x hx
    rw [profileFullPrimalScaled_near_at_radius hM ht htπ W (hM.2.2.1 x hx)]
  exact ⟨hi.congr he, (integral_congr_ae he.symm).trans_le hb⟩

theorem profileFullPrimalScaled_add {M P:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c weight t D κ:ℝ}{k:ℝ→ℝ}(hc:0<c)(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hκ:0≤κ)(hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {W W':V→V}(hW:ContinuousOn W M)(hW':ContinuousOn W' M)
    {x:V}(hx:‖x‖=1)
    (hRow:∀s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    profileFullPrimalScaled M P c weight t k (fun y=>W y+W' y) x=
      profileFullPrimalScaled M P c weight t k W x+profileFullPrimalScaled M P c weight t k W' x:=by
  let μ:Measure V:=(surfaceMeasure M).restrict P
  let K:=wedgeActualGreen weight t k x
  have hKI:Integrable K μ:=surface_divergence_kernel_integrable hM hn hw ht htπ hD hκ hI hK x hx hRow
  have hMI (Y:V→V)(hY:ContinuousOn Y M):Integrable (fun y=>K y•Y y) μ:=by
    obtain ⟨C,hC⟩:=(hM.1.image_of_continuousOn hY.norm).bddAbove
    apply Integrable.mono' (hKI.norm.const_mul (max 0 C))
      (hKI.aestronglyMeasurable.smul ((hY.aestronglyMeasurable hM.1.measurableSet).mono_measure Measure.restrict_le_self))
    filter_upwards [ae_restrict_of_ae (s:=P) (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)] with y hy
    change ‖K y•Y y‖≤max 0 C*‖K y‖
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC ⟨y,hy,rfl⟩).trans (le_max_right _ _)) (norm_nonneg _)
  have hi:=hMI _ (profileTangentialTransport_continuousOn x hW)
  have hj:=hMI _ (profileTangentialTransport_continuousOn x hW')
  unfold profileFullPrimalScaled
  rw [Measure.restrict_smul,integral_smul_measure,integral_smul_measure,integral_smul_measure,←smul_add]
  congr 1
  change (∫ y,K y•profileTangentialTransport x y (W y+W' y)∂μ)=_
  change Integrable (fun y=>K y•profileTangentialTransport x y (W y)) μ at hi
  change Integrable (fun y=>K y•profileTangentialTransport x y (W' y)) μ at hj
  rw [←integral_add hi hj]
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by
    dsimp [profileTangentialTransport]
    rw [inner_add_right,add_div,add_smul,smul_sub,smul_sub,smul_sub,smul_add,smul_add]
    abel

/-- Literal surface tangent separated into the density, derivative on
the spatial cutoff, and the only derivative-dependent profile term. -/
theorem profileTangentScaled_decomposition {M P:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c weight t D κ:ℝ}{k:ℝ→ℝ}(hc:0<c)(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hκ:0≤κ)(hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {χ f:V→ℝ}(hχ:ContDiff ℝ 1 χ)(hf:ContDiff ℝ 1 f){Φ:ℝ→ℝ}(hΦ:ContDiff ℝ 1 Φ)
    {x:V}(hx:‖x‖=1)(hP:MeasurableSet P)
    (hSupport:∀y∈M,y∉P→χ y=0∧surfaceGradient M χ y=0)
    (hRow:∀s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    let G(y:V):ℝ:=χ y*Φ (f y)
    c•surfaceKernelTangentLimit M weight t k G x=
      profileZeroPrimalScaled M P c weight t k G x-
        (profileFullPrimalScaled M P c weight t k (fun y=>Φ (f y)•surfaceGradient M χ y) x+
        profileFullPrimalScaled M P c weight t k (fun y=>(χ y*deriv Φ (f y))•surfaceGradient M f y) x):=by
  dsimp only
  let G(y:V):ℝ:=χ y*Φ (f y)
  let U(y:V):V:=Φ (f y)•surfaceGradient M χ y
  let W(y:V):V:=(χ y*deriv Φ (f y))•surfaceGradient M f y
  have hG:ContDiff ℝ 1 G:=hχ.mul (hΦ.comp hf)
  have hSplit:surfaceGradient M G=fun y=>U y+W y:=funext fun y=>profileTangential_derivative_split hχ hf hΦ y
  have hGS:∀y∈M,y∉P→G y=0∧surfaceGradient M G y=0:=by
    intro y hy hP'
    obtain ⟨hχ0,hχ1⟩:=hSupport y hy hP'
    simp [G,hSplit,U,W,hχ0,hχ1]
  have hU:ContinuousOn U M:=(hΦ.continuous.comp hf.continuous).continuousOn.smul
    (continuousOn_surfaceGradient hM.2.2.2.1 hχ)
  have hW:ContinuousOn W M:=(hχ.continuous.mul ((hΦ.continuous_deriv (by simp)).comp hf.continuous)).continuousOn.smul
    (continuousOn_surfaceGradient hM.2.2.2.1 hf)
  have he:=surfaceKernelTangentLimit_exact_signed hM hn hw ht htπ hD hκ hI hK x hx hG hP hGS hRow
  rw [he,smul_sub]
  have hA:profileZeroPrimalScaled M P c weight t k G x=
      c•(∫ y,wedgeActualGreen weight t k x y•(G y•profileTangentialZero M x y)∂(surfaceMeasure M).restrict P):=by
    rw [profileZeroPrimalScaled_eq M P hc.le];rfl
  have hB:profileFullPrimalScaled M P c weight t k (surfaceGradient M G) x=
      c•(∫ y,wedgeActualGreen weight t k x y•profileTangentialTransport x y (surfaceGradient M G y)∂(surfaceMeasure M).restrict P):=by
    unfold profileFullPrimalScaled
    rw [Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal hc.le]
  change _=profileZeroPrimalScaled M P c weight t k G x-(profileFullPrimalScaled M P c weight t k U x+profileFullPrimalScaled M P c weight t k W x)
  rw [←hA,←hB,hSplit,profileFullPrimalScaled_add hM hn hc hw ht htπ hD hκ hI hK hU hW hx hRow]
end YauGap.Rotation
