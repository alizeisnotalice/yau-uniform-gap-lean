module
public import YauGap.Rotation.ProfileTangentialDualActual

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

def profileNearPrimal (M P:Set V)(weight t δ:ℝ)(k:ℝ→ℝ)(W:V→V)(x:V):V:=
  ∫ y,((1-profileFarCutoff δ ⟪x,y⟫_ℝ)*wedgeActualGreen weight t k x y)•
    profileTangentialTransport x y (W y)∂(surfaceMeasure M).restrict P

theorem profileTangentialTransport_size {x y z:V}(hx:‖x‖=1)(hy:‖y‖=1)
    (hs:⟪x,y⟫_ℝ∈Icc 0 1):
    ‖profileTangentialTransport x y z‖≤3*‖z‖:=by
  rw [profileTangentialTransport_eq hs]
  unfold directSphereTransport
  have hA:|⟪x,z⟫_ℝ/(1+⟪x,y⟫_ℝ)|≤‖z‖:=by
    rw [abs_div,abs_of_nonneg (by linarith [hs.1] : 0≤1+⟪x,y⟫_ℝ)]
    exact (div_le_self (abs_nonneg _) (by linarith [hs.1])).trans
      (by simpa [hx] using abs_real_inner_le_norm x z)
  have hB:‖x+y‖≤2:=by simpa [hx,hy,one_add_one_eq_two] using norm_add_le x y
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have hP:=mul_le_mul hA hB (norm_nonneg (x+y)) (norm_nonneg z)
  linarith

theorem profileNearPrimal_pointwise_kernel_bound {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t δ D:ℝ}{k:ℝ→ℝ}(htπ:t≤π/2)(hδ:0<δ)(hD:0≤D)
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {x y:V}(hx:‖x‖=1)(hy:y∈M)(hne:x≠y)(z:V):
    ‖((1-profileFarCutoff δ ⟪x,y⟫_ℝ)*wedgeActualGreen weight t k x y)•
      profileTangentialTransport x y z‖≤
      (3*D)*(rootWedgeMetricTruncated (n-1) (2*δ) x y).toReal*‖z‖:=by
  let s:=⟪x,y⟫_ℝ
  let l:=Real.arccos s
  let L:=wedgeActualGreen weight t k x y
  have hy1:=hM.2.2.1 y hy
  by_cases hlt:l<t
  · have hs0:0≤s:=by
      by_contra! hs0
      have hA:π/2≤l:=by rw [←arccos_zero];exact arccos_le_arccos hs0.le
      exact not_lt_of_ge (htπ.trans hA) hlt
    have hs1:s≤1:=by simpa [hx,hy1] using real_inner_le_norm x y
    by_cases hd:2*δ≤dist x y
    · have hh:=profileFar_chord_sq hx hy1
      have hcut:2*δ^2≤1-s:=by nlinarith only [pow_le_pow_left₀ (by positivity : 0≤2*δ) hd 2,hh]
      change ‖((1-profileFarCutoff δ s)*L)•profileTangentialTransport x y z‖≤_
      rw [profileFarCutoff_one hδ hcut,sub_self,zero_mul,zero_smul,norm_zero]
      positivity
    · have hdist:=profileFar_chord_le_angle hx hy1
      have hd0:0<dist x y:=dist_pos.mpr hne
      have hZ:rootWedgeMetricTruncated (n-1) t x y=rootWedgeMetricTruncated (n-1) (2*δ) x y:=by
        unfold rootWedgeMetricTruncated
        rw [if_pos ⟨hd0,hdist.trans_lt hlt⟩,if_pos ⟨hd0,lt_of_not_ge hd⟩]
      have hKb:=surfaceDivergence_kernel_metric_bound hM hn hD hK hx hy hne
      rw [hZ] at hKb
      have hC:=profileFarCutoff_bounds δ s
      have hfac:|1-profileFarCutoff δ s|≤1:=by
        rw [abs_of_nonneg (sub_nonneg.mpr hC.2)]
        linarith[hC.1]
      change ‖((1-profileFarCutoff δ s)*L)•profileTangentialTransport x y z‖≤_
      rw [norm_smul,Real.norm_eq_abs,abs_mul]
      refine (mul_le_mul ((mul_le_of_le_one_left (abs_nonneg L) hfac).trans hKb)
        (profileTangentialTransport_size hx hy1 ⟨hs0,hs1⟩) (norm_nonneg _) (by positivity)).trans_eq ?_
      ring
  · have hL:L=0:=radialCompactGreen_outer n weight t k (le_of_not_gt hlt)
    change ‖((1-profileFarCutoff δ s)*L)•profileTangentialTransport x y z‖≤_
    rw [hL,mul_zero,zero_smul,norm_zero]
    positivity

/-- Actual near-diagonal part has the original surface Schur factor
O(κ δ) in norm. The cutoff error is not an assumed small remainder. -/
theorem profileNearPrimal_schur {M P Q:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t δ D κ C:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hδ:0<δ)(hD:0≤D)(hκ:0≤κ)(hC:0≤C)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {W:V→V}(hW:ContinuousOn W M)
    (hRow:∀ x s,0<s→s≤max t (2*δ)→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n))
    (hCol:∀ y s,0<s→s≤2*δ→((surfaceMeasure M).restrict Q) (ball y s)≤ENNReal.ofReal (C*s^n)):
    (∫⁻ x,ENNReal.ofReal ‖profileNearPrimal M P weight t δ k W x‖^2∂(surfaceMeasure M).restrict Q)≤
      ENNReal.ofReal ((3*D)^2*(4*(2:ℝ)^(n-1)*δ)^2*κ*C)*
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
  have hR (x:V):(∫⁻ y,rootWedgeMetricTruncated d (2*δ) x y∂μ)≤ENNReal.ofReal (4*(2:ℝ)^d*κ*δ):=by
    have hh:=surface_divergence_order_row μ d (by positivity:0<2*δ) hκ x
      (fun s hs hst=>by
        have he:d+1=n:=by dsimp[d];omega
        simpa only [he] using hRow x s hs (hst.trans (le_max_right _ _)))
    convert hh using 1 <;> ring
  have hL (y:V):(∫⁻ x,rootWedgeMetricTruncated d (2*δ) x y∂ν)≤ENNReal.ofReal (4*(2:ℝ)^d*C*δ):=by
    simp_rw [show ∀ x:V,rootWedgeMetricTruncated d (2*δ) x y=rootWedgeMetricTruncated d (2*δ) y x from
      fun x=>by simp [rootWedgeMetricTruncated,dist_comm x y]]
    have hh:=surface_divergence_order_row ν d (by positivity:0<2*δ) hC y
      (fun s hs hst=>by
        have he:d+1=n:=by dsimp[d];omega
        simpa only [he] using hCol y s hs hst)
    convert hh using 1 <;> ring
  have hKm:Measurable (Function.uncurry (rootWedgeMetricTruncated (X:=V) d (2*δ))):=by
    have hm:Measurable (fun p:V×V=>dist p.1 p.2):=measurable_fst.dist measurable_snd
    unfold rootWedgeMetricTruncated Function.uncurry
    exact (measurable_const.div (hm.pow_const d)).ennreal_ofReal.ite
      ((measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)) measurable_const
  let C₁:=ENNReal.ofReal (3*D)
  have hp (x:V)(hx:x∈M):ENNReal.ofReal ‖profileNearPrimal M P weight t δ k W x‖≤
      C₁*(∫⁻ y,rootWedgeMetricTruncated d (2*δ) x y*A y∂μ):=by
    let K:=wedgeActualGreen weight t k x
    let J(y:V):ℝ:=1-profileFarCutoff δ ⟪x,y⟫_ℝ
    let T(y:V):V:=J y•profileTangentialTransport x y (W y)
    have hKI:Integrable K μ:=surface_divergence_kernel_integrable hM hn hw ht htπ hD hκ hI hK x
      (hM.2.2.1 x hx) (fun s hs hst=>hRow x s hs (hst.trans (le_max_left _ _)))
    have hTc:ContinuousOn T M:=((continuous_const.sub ((profileFarCutoff_smooth δ).continuous.comp
      (innerSL ℝ x).continuous)).continuousOn).smul (profileTangentialTransport_continuousOn x hW)
    obtain ⟨A₀,hA₀⟩:=(hM.1.image_of_continuousOn hTc.norm).bddAbove
    have hInt:Integrable (fun y=>K y•T y) μ:=by
      apply Integrable.mono' (hKI.norm.const_mul (max 0 A₀))
        (hKI.aestronglyMeasurable.smul ((hTc.aestronglyMeasurable hM.1.measurableSet).mono_measure Measure.restrict_le_self |> fun z=>z))
      -- hTc already on surfaceMeasure; order of restriction inferred explicitly below
      filter_upwards [hMμ] with y hy
      change ‖K y•T y‖≤max 0 A₀*‖K y‖
      rw [norm_smul,mul_comm]
      exact mul_le_mul_of_nonneg_right ((hA₀ ⟨y,hy,rfl⟩).trans (le_max_right _ _)) (norm_nonneg _)
    have hEq:profileNearPrimal M P weight t δ k W x=∫ y,K y•T y∂μ:=by
      unfold profileNearPrimal
      apply integral_congr_ae
      exact ae_of_all _ fun y=>by dsimp[K,J,T];rw [smul_smul,mul_comm]
    rw [hEq]
    refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hInt.norm (ae_of_all _ fun _=>norm_nonneg _),←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hne:∀ᵐ y∂μ,y≠x:=ae_restrict_of_ae (μ:=surfaceMeasure M) (by
      rw [ae_iff];simpa using Absorption.surfaceMeasure_singleton (by omega:0<n) M x)
    apply lintegral_mono_ae
    filter_upwards [hMμ,hne] with y hy hxy
    have hh:=profileNearPrimal_pointwise_kernel_bound hM hn htπ hδ hD hK
      (hM.2.2.1 x hx) hy hxy.symm (W y)
    have hf:rootWedgeMetricTruncated d (2*δ) x y≠⊤:=by unfold rootWedgeMetricTruncated;split_ifs <;> simp
    have he:‖K y•T y‖=‖((1-profileFarCutoff δ ⟪x,y⟫_ℝ)*wedgeActualGreen weight t k x y)•
      profileTangentialTransport x y (W y)‖:=by dsimp[K,T,J];rw [smul_smul,mul_comm]
    rw [he]
    refine (ENNReal.ofReal_le_ofReal hh).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hf]
    simp [A,C₁,hy,d,mul_assoc]
  have hPB:∀ᵐ x∂ν,ENNReal.ofReal ‖profileNearPrimal M P weight t δ k W x‖^2≤
      C₁^2*(∫⁻ y,rootWedgeMetricTruncated d (2*δ) x y*A y∂μ)^2:=by
    filter_upwards [hMν] with x hx
    rw [←mul_pow]; exact pow_le_pow_left₀ (by positivity) (hp x hx) 2
  have hAct:Measurable (fun x=>∫⁻ y,rootWedgeMetricTruncated d (2*δ) x y*A y∂μ):=
    (hKm.mul (hAm.comp measurable_snd)).lintegral_prod_right'
  calc
    _≤∫⁻ x,C₁^2*(∫⁻ y,rootWedgeMetricTruncated d (2*δ) x y*A y∂μ)^2∂ν:=lintegral_mono_ae hPB
    _=C₁^2*(∫⁻ x,(∫⁻ y,rootWedgeMetricTruncated d (2*δ) x y*A y∂μ)^2∂ν):=lintegral_const_mul _ (hAct.pow_const 2)
    _≤C₁^2*(ENNReal.ofReal (4*(2:ℝ)^d*κ*δ)*ENNReal.ofReal (4*(2:ℝ)^d*C*δ)*(∫⁻ y,A y^2∂μ)):=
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
