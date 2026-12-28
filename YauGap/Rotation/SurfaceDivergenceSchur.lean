module
public import YauGap.Rotation.SurfaceDivergenceVector

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem surfaceKernelTangentLimit_order_bound {M P:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t D κ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hD:0≤D)(hκ:0≤κ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (x:V)(hx:‖x‖=1){G:V→ℝ}(hG:ContDiff ℝ 1 G)(hP:MeasurableSet P)
    (hSupport:∀ y∈M,y∉P→G y=0∧surfaceGradient M G y=0)
    (hRow:∀ s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    ENNReal.ofReal ‖surfaceKernelTangentLimit M weight t k G x‖≤
      ENNReal.ofReal ((3*(n:ℝ)+7)*D)*
        (∫⁻ y,rootWedgeMetricTruncated (n-1) t x y*
          ENNReal.ofReal (|G y|+‖surfaceGradient M G y‖)∂(surfaceMeasure M).restrict P):=by
  let μ:=surfaceMeasure M
  let ν:=μ.restrict P
  let K:=wedgeActualGreen weight t k x
  let B (y:V):ℝ:=|G y|+‖surfaceGradient M G y‖
  have hC:ContinuousOn B M:=hG.continuous.abs.continuousOn.add
    (continuousOn_surfaceGradient hM.2.2.2.1 hG).norm
  obtain ⟨A,hA⟩:=(hM.1.image_of_continuousOn hC).bddAbove
  have hB (y:V)(hy:y∈M):‖B y‖≤max 0 A:=by
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [B]; positivity)]
    exact (hA ⟨y,hy,rfl⟩).trans (le_max_right _ _)
  have hKI:Integrable K ν:=surface_divergence_kernel_integrable hM hn hw ht htπ hD hκ hI hK x hx hRow
  have hmeas:AEStronglyMeasurable B ν:=(hC.aestronglyMeasurable hM.1.measurableSet).mono_measure Measure.restrict_le_self
  have hBI:Integrable (fun y=>|K y| * B y) ν:=by
    apply Integrable.mono' (hKI.norm.const_mul (max 0 A))
      (hKI.abs.aestronglyMeasurable.mul hmeas)
    filter_upwards [ae_restrict_of_ae (s:=P) (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)] with y hy
    change ‖|K y| * B y‖≤max 0 A*‖K y‖
    rw [norm_mul,Real.norm_eq_abs,abs_abs,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (hB y hy) (abs_nonneg _)
  have hRes:(∫ y,|K y| * B y∂μ)=∫ y,|K y| * B y∂ν:=by
    rw [←setIntegral_eq_integral_of_ae_compl_eq_zero]
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy hyP
    simp [B,(hSupport y hy hyP).1,(hSupport y hy hyP).2]
  have hL:=surfaceKernelTangentLimit_bound hM hn hw ht htπ hD hκ hI hK x hx hG hP hSupport hRow
  change ‖surfaceKernelTangentLimit M weight t k G x‖≤(3*(n:ℝ)+7)*∫ y,|K y| * B y∂μ at hL
  rw [hRes] at hL
  refine (ENNReal.ofReal_le_ofReal hL).trans ?_
  rw [ENNReal.ofReal_mul (by positivity),ofReal_integral_eq_lintegral_ofReal hBI
      (ae_of_all _ fun y=>by dsimp [B]; positivity),
      ENNReal.ofReal_mul (by positivity : 0≤3*(n:ℝ)+7),mul_assoc]
  apply mul_le_mul_right
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · apply lintegral_mono_ae
    have hne:∀ᵐ y∂ν,y≠x:=ae_restrict_of_ae (μ:=surfaceMeasure M) (by
      rw [ae_iff]; simpa using Absorption.surfaceMeasure_singleton (by omega : 0<n) M x)
    filter_upwards [ae_restrict_of_ae (s:=P) (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet),hne] with y hy hxy
    let l:=Real.arccos ⟪x,y⟫_ℝ
    by_cases hs:0<l∧l<t
    · rw [←mul_assoc]
      refine le_trans ?_ (mul_le_mul_left (mul_le_mul_right
          (root_wedge_order_kernel_le_metric hn hx (hM.2.2.1 y hy) hxy.symm t) (ENNReal.ofReal D)) _)
      rw [wedgeOrderOneKernel,if_pos hs,←ENNReal.ofReal_mul hD,←ENNReal.ofReal_mul (mul_nonneg hD (Real.rpow_nonneg hs.1.le _))]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (hK l hs) (by dsimp[B]; positivity)
    · have hz:radialCompactGreen n weight t k l=0:=by simp [radialCompactGreen,hs]
      change ENNReal.ofReal (|radialCompactGreen n weight t k l| * B y)≤_
      rw [hz,abs_zero,zero_mul,ENNReal.ofReal_zero]; exact zero_le

/-- Surface-to-surface Schur bound for the genuine regularized tangent limit
with independent physical input and output restrictions. -/
theorem surfaceKernelTangentLimit_schur {M P Q:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t D κ C:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hκ:0≤κ)(hC:0≤C)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {G:V→ℝ}(hG:ContDiff ℝ 1 G)(hP:MeasurableSet P)
    (hSupport:∀ y∈M,y∉P→G y=0∧surfaceGradient M G y=0)
    (hRow:∀ x s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n))
    (hCol:∀ y s,0<s→s≤t→((surfaceMeasure M).restrict Q) (ball y s)≤ENNReal.ofReal (C*s^n)):
    (∫⁻ x,ENNReal.ofReal (‖surfaceKernelTangentLimit M weight t k G x‖^2)∂(surfaceMeasure M).restrict Q)≤
      ENNReal.ofReal ((((3*(n:ℝ)+7)*D)^2)*(2*(2:ℝ)^(n-1)*t)^2*κ*C)*
        (∫⁻ y,(ENNReal.ofReal (|G y|+‖surfaceGradient M G y‖))^2∂(surfaceMeasure M).restrict P):=by
  classical
  let μ:Measure V:=(surfaceMeasure M).restrict P
  let ν:Measure V:=(surfaceMeasure M).restrict Q
  let d:=n-1
  let A:=fun y=>ENNReal.ofReal (M.piecewise (fun y=>|G y|+‖surfaceGradient M G y‖) 0 y)
  have hAm:Measurable A:=((hG.continuous.abs.continuousOn.add (continuousOn_surfaceGradient hM.2.2.2.1 hG).norm).measurable_piecewise continuousOn_const hM.1.measurableSet).ennreal_ofReal
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hνS:∀ᵐ x∂ν,‖x‖=1:=(ae_restrict_of_ae (s:=Q)
      (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)).mono (hM.2.2.1)
  have hMems:∀ᵐ y∂surfaceMeasure M,y∈M:=ae_restrict_mem hM.1.measurableSet
  have hR (x:V):(∫⁻ y,rootWedgeMetricTruncated d t x y∂μ)≤ENNReal.ofReal (2*(2:ℝ)^d*κ*t):=
    surface_divergence_order_row μ d ht hκ x (fun s hs hst=>by
      have he:d+1=n:=by dsimp[d];omega
      simpa only [he] using hRow x s hs hst)
  have hL (y:V):(∫⁻ x,rootWedgeMetricTruncated d t x y∂ν)≤ENNReal.ofReal (2*(2:ℝ)^d*C*t):=by
    simp_rw [show ∀ x:V,rootWedgeMetricTruncated d t x y=rootWedgeMetricTruncated d t y x from
      fun x=>by simp [rootWedgeMetricTruncated,dist_comm x y]]
    exact surface_divergence_order_row ν d ht hC y (fun s hs hst=>by
      have he:d+1=n:=by dsimp[d];omega
      simpa only [he] using hCol y s hs hst)
  have hKm:Measurable (Function.uncurry (rootWedgeMetricTruncated (X:=V) d t)):=by
    have hm:Measurable (fun p:V×V=>dist p.1 p.2):=measurable_fst.dist measurable_snd
    unfold rootWedgeMetricTruncated Function.uncurry
    exact (measurable_const.div (hm.pow_const d)).ennreal_ofReal.ite
      ((measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)) measurable_const
  let C₁:=ENNReal.ofReal ((3*(n:ℝ)+7)*D)
  have hPB:∀ᵐ x∂ν,ENNReal.ofReal ‖surfaceKernelTangentLimit M weight t k G x‖^2≤
      C₁^2*(∫⁻ y,rootWedgeMetricTruncated d t x y*A y∂μ)^2:=by
    filter_upwards [hνS] with x hx
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity) _ 2
    refine (surfaceKernelTangentLimit_order_bound hM hn hw ht htπ hD hκ hI hK x hx hG hP hSupport (hRow x)).trans ?_
    apply mul_le_mul_right
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae (s:=P) hMems] with y hy
    simp [A,hy,d]
  have hAct:Measurable (fun x=>∫⁻ y,rootWedgeMetricTruncated d t x y*A y∂μ):=
    (hKm.mul (hAm.comp measurable_snd)).lintegral_prod_right'
  calc
    _≤∫⁻ x,C₁^2*(∫⁻ y,rootWedgeMetricTruncated d t x y*A y∂μ)^2∂ν:=by
      simp_rw [ENNReal.ofReal_pow (norm_nonneg _)]
      exact lintegral_mono_ae hPB
    _=C₁^2*(∫⁻ x,(∫⁻ y,rootWedgeMetricTruncated d t x y*A y∂μ)^2∂ν):=lintegral_const_mul _ (hAct.pow_const 2)
    _≤C₁^2*(ENNReal.ofReal (2*(2:ℝ)^d*κ*t)*ENNReal.ofReal (2*(2:ℝ)^d*C*t)*(∫⁻ y,A y^2∂μ)):=
      mul_le_mul_right (root_wedge_schur_sq μ ν _ hKm A hAm _ _ hR hL) _
    _=_:=by
      have hAeq:(∫⁻ y,A y^2∂μ)=(∫⁻ y,(ENNReal.ofReal (|G y|+‖surfaceGradient M G y‖))^2∂μ):=by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae (s:=P) hMems] with y hy
        simp [A,hy]
      rw [hAeq]
      dsimp[C₁,d,μ]
      rw [←ENNReal.ofReal_pow (by positivity),←mul_assoc,←mul_assoc,
        ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
      congr 1; congr 1; ring

end YauGap.Rotation
