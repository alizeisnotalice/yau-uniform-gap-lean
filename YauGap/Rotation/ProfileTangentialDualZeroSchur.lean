module
public import YauGap.Rotation.ProfileTangentialDualZero

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal Classical
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

def profileZeroPrimal (M P:Set V)(weight t:ℝ)(k:ℝ→ℝ)(W:V→ℝ)(x:V):V:=
  ∫ y,wedgeActualGreen weight t k x y•(W y•profileTangentialZero M x y)∂(surfaceMeasure M).restrict P

theorem profileZeroPrimal_pointwise_kernel_bound {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t D:ℝ}{k:ℝ→ℝ}(htπ:t≤π/2)(hD:0≤D)
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {x y:V}(hx:‖x‖=1)(hy:y∈M)(hne:x≠y)(w:ℝ):
    ‖wedgeActualGreen weight t k x y•(w•profileTangentialZero M x y)‖≤
      ((3*(n:ℝ)+3)*D)*(rootWedgeMetricTruncated (n-1) t x y).toReal*‖w‖:=by
  let s:=⟪x,y⟫_ℝ
  let l:=Real.arccos s
  by_cases hlt:l<t
  · have hs0:0≤s:=by
      by_contra! hs0
      have hA:π/2≤l:=by rw [←arccos_zero];exact arccos_le_arccos hs0.le
      exact not_lt_of_ge (htπ.trans hA) hlt
    have hs1:s≤1:=by simpa [hx,hM.2.2.1 y hy] using real_inner_le_norm x y
    have hKsize:=surfaceDivergence_kernel_metric_bound hM hn hD hK hx hy hne
    have hZ:=profileTangentialZero_size hM hx hy ⟨hs0,hs1⟩
    rw [norm_smul,norm_smul,Real.norm_eq_abs]
    have h1:=mul_le_mul_of_nonneg_left hZ (abs_nonneg w)
    refine (mul_le_mul hKsize h1 (by positivity) (by positivity)).trans_eq ?_
    rw [Real.norm_eq_abs]
    ring
  · have hh:wedgeActualGreen weight t k x y=0:=radialCompactGreen_outer n weight t k (le_of_not_gt hlt)
    rw [hh,zero_smul,norm_zero]
    positivity
theorem profileZeroPrimal_schur {M P Q:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t D κ C:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hκ:0≤κ)(hC:0≤C)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {W:V→ℝ}(hW:ContinuousOn W M)
    (hRow:∀ x s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n))
    (hCol:∀ y s,0<s→s≤t→((surfaceMeasure M).restrict Q) (ball y s)≤ENNReal.ofReal (C*s^n)):
    (∫⁻ x,ENNReal.ofReal ‖profileZeroPrimal M P weight t k W x‖^2∂(surfaceMeasure M).restrict Q)≤
      ENNReal.ofReal (((3*(n:ℝ)+3)*D)^2*(2*(2:ℝ)^(n-1)*t)^2*κ*C)*
      (∫⁻ y,ENNReal.ofReal ‖W y‖^2∂(surfaceMeasure M).restrict P):=by
  classical
  let μ:Measure V:=(surfaceMeasure M).restrict P
  let ν:Measure V:=(surfaceMeasure M).restrict Q
  let d:=n-1
  let A:=fun y=>ENNReal.ofReal (M.piecewise (fun y=>‖W y‖) 0 y)
  have hAm:Measurable A:=(hW.norm.measurable_piecewise continuousOn_const hM.1.measurableSet).ennreal_ofReal
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hMμ:∀ᵐ y∂μ,y∈M:=ae_restrict_of_ae (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)
  have hMν:∀ᵐ x∂ν,x∈M:=ae_restrict_of_ae (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)
  have hR (x:V):(∫⁻ y,rootWedgeMetricTruncated d (t) x y∂μ)≤ENNReal.ofReal (2*(2:ℝ)^d*κ*t):=by
    have hh:=surface_divergence_order_row μ d ht hκ x
      (fun s hs hst=>by
        have he:d+1=n:=by dsimp[d];omega
        simpa only [he] using hRow x s hs hst)
    convert hh using 1 <;> ring
  have hL (y:V):(∫⁻ x,rootWedgeMetricTruncated d (t) x y∂ν)≤ENNReal.ofReal (2*(2:ℝ)^d*C*t):=by
    simp_rw [show ∀ x:V,rootWedgeMetricTruncated d (t) x y=rootWedgeMetricTruncated d (t) y x from
      fun x=>by simp [rootWedgeMetricTruncated,dist_comm x y]]
    have hh:=surface_divergence_order_row ν d ht hC y
      (fun s hs hst=>by
        have he:d+1=n:=by dsimp[d];omega
        simpa only [he] using hCol y s hs hst)
    convert hh using 1 <;> ring
  have hKm:Measurable (Function.uncurry (rootWedgeMetricTruncated (X:=V) d (t))):=by
    have hm:Measurable (fun p:V×V=>dist p.1 p.2):=measurable_fst.dist measurable_snd
    unfold rootWedgeMetricTruncated Function.uncurry
    exact (measurable_const.div (hm.pow_const d)).ennreal_ofReal.ite
      ((measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)) measurable_const
  let C₁:=ENNReal.ofReal ((3*(n:ℝ)+3)*D)
  have hp (x:V)(hx:x∈M):ENNReal.ofReal ‖profileZeroPrimal M P weight t k W x‖≤
      C₁*(∫⁻ y,rootWedgeMetricTruncated d (t) x y*A y∂μ):=by
    let K:=wedgeActualGreen weight t k x
    let T(y:V):V:=W y•profileTangentialZero M x y
    have hKI:Integrable K μ:=surface_divergence_kernel_integrable hM hn hw ht htπ hD hκ hI hK x
      (hM.2.2.1 x hx) (fun s hs hst=>hRow x s hs hst)
    have hTc:ContinuousOn T M:=hW.smul (profileTangentialZero_continuousOn hM x)
    obtain ⟨A₀,hA₀⟩:=(hM.1.image_of_continuousOn hTc.norm).bddAbove
    have hInt:Integrable (fun y=>K y•T y) μ:=by
      apply Integrable.mono' (hKI.norm.const_mul (max 0 A₀))
        (hKI.aestronglyMeasurable.smul ((hTc.aestronglyMeasurable hM.1.measurableSet).mono_measure Measure.restrict_le_self |> fun z=>z))
      -- hTc already on surfaceMeasure; order of restriction inferred explicitly below
      filter_upwards [hMμ] with y hy
      change ‖K y•T y‖≤max 0 A₀*‖K y‖
      rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_right ((hA₀ ⟨y,hy,rfl⟩).trans (le_max_right _ _)) (norm_nonneg _)
    change ENNReal.ofReal ‖∫ y,K y•T y∂μ‖≤_
    refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hInt.norm (ae_of_all _ fun _=>norm_nonneg _),←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hne:∀ᵐ y∂μ,y≠x:=ae_restrict_of_ae (μ:=surfaceMeasure M) (by
      rw [ae_iff];simpa using Absorption.surfaceMeasure_singleton (by omega:0<n) M x)
    apply lintegral_mono_ae
    filter_upwards [hMμ,hne] with y hy hxy
    have hh:=profileZeroPrimal_pointwise_kernel_bound hM hn htπ hD hK
      (hM.2.2.1 x hx) hy hxy.symm (W y)
    have hf:rootWedgeMetricTruncated d t x y≠⊤:=by unfold rootWedgeMetricTruncated;split_ifs <;> simp
    refine (ENNReal.ofReal_le_ofReal hh).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hf]
    simp [A,C₁,hy,d,mul_assoc]
  have hPB:∀ᵐ x∂ν,ENNReal.ofReal ‖profileZeroPrimal M P weight t k W x‖^2≤
      C₁^2*(∫⁻ y,rootWedgeMetricTruncated d (t) x y*A y∂μ)^2:=by
    filter_upwards [hMν] with x hx
    rw [←mul_pow]; exact pow_le_pow_left₀ (by positivity) (hp x hx) 2
  have hAct:Measurable (fun x=>∫⁻ y,rootWedgeMetricTruncated d (t) x y*A y∂μ):=
    (hKm.mul (hAm.comp measurable_snd)).lintegral_prod_right'
  calc
    _≤∫⁻ x,C₁^2*(∫⁻ y,rootWedgeMetricTruncated d (t) x y*A y∂μ)^2∂ν:=lintegral_mono_ae hPB
    _=C₁^2*(∫⁻ x,(∫⁻ y,rootWedgeMetricTruncated d (t) x y*A y∂μ)^2∂ν):=lintegral_const_mul _ (hAct.pow_const 2)
    _≤C₁^2*(ENNReal.ofReal (2*(2:ℝ)^d*κ*t)*ENNReal.ofReal (2*(2:ℝ)^d*C*t)*(∫⁻ y,A y^2∂μ)):=
      mul_le_mul_right (root_wedge_schur_sq μ ν _ hKm A hAm _ _ hR hL) _
    _=_:=by
      have hAeq:(∫⁻ y,A y^2∂μ)=(∫⁻ y,ENNReal.ofReal ‖W y‖^2∂μ):=by
        apply lintegral_congr_ae
        filter_upwards [hMμ] with y hy
        simp [A,hy]
      rw [hAeq]
      dsimp[C₁,d,μ]
      rw [←ENNReal.ofReal_pow (by positivity),←mul_assoc,←mul_assoc,
        ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
      congr 1;congr 1;ring

end YauGap.Rotation
