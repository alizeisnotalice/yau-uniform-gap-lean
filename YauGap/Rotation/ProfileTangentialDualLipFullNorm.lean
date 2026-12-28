module
public import YauGap.Rotation.ProfileTangentialDualLipExact

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure Real
open scoped ContDiff ENNReal Topology InnerProductSpace NNReal Classical
namespace YauGap.Rotation
open Geometry Hodge YauGap.Sampling
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem profileFarPrimalScaled_integrable_sq {M O:Set V}(hM:Hypersurface M)
    {c weight t δ:ℝ}{k:ℝ→ℝ}(hc:0≤c)(hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hδ:0<δ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {W:V→V}(hW:ContinuousOn W M):
    Integrable (fun x=>‖profileFarPrimalScaled M univ c weight t δ k W x‖^2)
      ((ENNReal.ofReal c•surfaceMeasure M).restrict O):=by
  let μ:Measure V:=ENNReal.ofReal c•surfaceMeasure M
  let ν:=μ.restrict O
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hμfin:IsFiniteMeasure μ:=by
    refine ⟨?_⟩
    dsimp[μ]
    rw [Measure.smul_apply]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  letI:IsFiniteMeasure μ:=hμfin
  let L(x y:V):V:=profileFarAngle n weight t δ k ⟪x,y⟫_ℝ•profileTangentialTransport x y (W y)
  have hφ:=profileFarAngle_C1 (n:=n) hw ht htπ hδ hI
  have hW₂:ContinuousOn (fun p:V×V=>W p.2) (M×ˢM):=
    hW.comp continuous_snd.continuousOn (fun _ hp=>hp.2)
  have hD:=wedgeTransportDenom_smooth.continuous
  have hs:Continuous (fun p:V×V=>⟪p.1,p.2⟫_ℝ):=continuous_fst.inner continuous_snd
  have hT:ContinuousOn (fun p:V×V=>profileTangentialTransport p.1 p.2 (W p.2)) (M×ˢM):=
    hW₂.sub (((continuous_fst.continuousOn.inner hW₂).div (hD.comp hs).continuousOn
      (fun p _=>(wedgeTransportDenom_pos _).ne')).smul (continuous_fst.add continuous_snd).continuousOn)
  have hLc:ContinuousOn (fun p:V×V=>L p.1 p.2) (M×ˢM):=(hφ.continuous.comp hs).continuousOn.smul hT
  obtain ⟨B,hB⟩:=((hM.1.prod hM.1).image_of_continuousOn hLc.norm).bddAbove
  let B₀:=max 0 B
  have hB₀:0≤B₀:=le_max_left _ _
  have hN(x y:V)(hx:x∈M)(hy:y∈M):‖L x y‖≤B₀:=(hB ⟨(x,y),⟨hx,hy⟩,rfl⟩).trans (le_max_right _ _)
  have hMμ:∀ᵐ y∂μ,y∈M:=Measure.ae_smul_measure (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet) _
  have hMν:∀ᵐ y∂ν,y∈M:=ae_restrict_of_ae hMμ
  have hMe:=profileFarPrimalScaled_measurable hM (P:=univ) (c:=c) (δ:=δ) hw ht htπ hI hW
  have hBound(x:V)(hx:x∈M):‖profileFarPrimalScaled M univ c weight t δ k W x‖≤B₀*μ.real univ:=by
    unfold profileFarPrimalScaled
    rw [Measure.restrict_univ]
    change ‖∫ y,L x y∂μ‖≤_
    have hC:ContinuousOn (L x) M:=(hφ.continuous.comp (innerSL ℝ x).continuous).continuousOn.smul
      (profileTangentialTransport_continuousOn x hW)
    have hh:IntegrableOn (L x) M (surfaceMeasure M):=hC.integrableOn_compact hM.1
    have hg:Integrable (L x) (surfaceMeasure M):=by
      simpa only [IntegrableOn,surfaceMeasure,Measure.restrict_restrict hM.1.measurableSet,inter_self] using hh
    have hi:Integrable (L x) μ:=hg.smul_measure ENNReal.ofReal_ne_top
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _≤∫ y,B₀∂μ:=integral_mono_ae hi.norm (integrable_const _) (hMμ.mono fun y hy=>hN x y hx hy)
      _=_:=by rw [integral_const,smul_eq_mul,mul_comm]
  apply Integrable.of_bound (hMe.norm.pow_const 2).aestronglyMeasurable ((B₀*μ.real univ)^2)
  filter_upwards [hMν] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hBound x hx) 2

theorem profileFullPrimalScaled_norm_bound_continuous {M P Q:Set V}(hM:Hypersurface M)(hP:MeasurableSet P)
    (hn:2≤n)
    {c weight t δ D κ C:ℝ}{k:ℝ→ℝ}(hc:0<c)(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hδ:0<δ)(hD:0≤D)(hκ:0≤κ)(hC:0≤C)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {W:V→V}(hW:ContinuousOn W M)
    (hRow:∀ x s,0<s→s≤max t (2*δ)→((ENNReal.ofReal c•surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n))
    (hCol:∀ y s,0<s→s≤2*δ→((ENNReal.ofReal c•surfaceMeasure M).restrict Q) (ball y s)≤ENNReal.ofReal (C*s^n))
    (hSupp:∀ y∈M,y∉P→W y=0):
    (∫ x,‖profileFullPrimalScaled M P c weight t k W x‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict Q)≤
      2*(((3*D)^2*(4*(2:ℝ)^(n-1)*δ)^2*κ*C)*(∫ y,‖W y‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict P))+
      2*(∫ x,‖profileFarPrimalScaled M univ c weight t δ k W x‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict Q):=by
  let μ:Measure V:=(ENNReal.ofReal c•surfaceMeasure M).restrict Q
  let U:=profileFullPrimalScaled M P c weight t k W
  let V₁:=profileNearPrimalScaled M P c weight t δ k W
  let V₂:=profileFarPrimalScaled M univ c weight t δ k W
  obtain ⟨hi,hb⟩:=profileNearPrimalScaled_schur_real hM hn hc hw ht htπ hδ hD hκ hC hI hK hW hRow hCol
  have hj:Integrable (fun x=>‖V₂ x‖^2) μ:=profileFarPrimalScaled_integrable_sq hM hc.le hw ht htπ hδ hI hW
  have hFC:Measurable V₂:=profileFarPrimalScaled_measurable hM hw ht htπ hI hW
  have hMe:∀ᵐ y∂μ,y∈M:=ae_restrict_of_ae
    (Measure.ae_smul_measure (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet) _)
  have hRow₀ (x:V) s (hs:0<s)(hst:s≤t):((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal ((κ/c)*s^n):=by
    have hh:=hRow x s hs (hst.trans (le_max_left _ _))
    rw [Measure.restrict_smul,Measure.smul_apply] at hh
    have he:ENNReal.ofReal c*ENNReal.ofReal ((κ/c)*s^n)=ENNReal.ofReal (κ*s^n):=by
      rw [←ENNReal.ofReal_mul hc.le];congr 1;field_simp [hc.ne']
    rw [←he] at hh
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp hh
  have he:∀ᵐ x∂μ,U x=V₁ x+V₂ x:=by
    filter_upwards [hMe] with x hx
    have hh:=profileFullPrimalScaled_split hM hn hc hw ht htπ hD (div_nonneg hκ hc.le)
      hI hK (δ:=δ) hW (hM.2.2.1 x hx) (hRow₀ x)
    rw [profileFarPrimalScaled_restrict hM hSupp] at hh
    exact hh
  have hle:∀ᵐ x∂μ,‖U x‖^2≤2*‖V₁ x‖^2+2*‖V₂ x‖^2:=by
    filter_upwards [he] with x hx
    rw [hx]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith [sq_nonneg (‖V₁ x‖-‖V₂ x‖)]
  have hm:Integrable (fun x=>2*‖V₁ x‖^2+2*‖V₂ x‖^2) μ:=(hi.const_mul 2).add (hj.const_mul 2)
  have hUi:Integrable (fun x=>‖U x‖^2) μ:=by
    refine hm.mono' ?_ ?_
    · have hUM:AEStronglyMeasurable U μ:=
        ((profileNearPrimalScaled_measurable hM (P:=P) (c:=c) (δ:=δ) hw ht htπ hI hW).aestronglyMeasurable.add
          hFC.aestronglyMeasurable).congr (he.mono fun _ hx=>hx.symm)
      exact hUM.norm.pow 2
    · filter_upwards [hle] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hx
  calc
    _≤∫ x,2*‖V₁ x‖^2+2*‖V₂ x‖^2∂μ:=integral_mono_ae hUi hm hle
    _=2*(∫ x,‖V₁ x‖^2∂μ)+2*(∫ x,‖V₂ x‖^2∂μ):=by
      rw [integral_add (hi.const_mul 2) (hj.const_mul 2),integral_const_mul,integral_const_mul]
    _≤_:=add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num : 0≤(2:ℝ))) le_rfl


end YauGap.Rotation
