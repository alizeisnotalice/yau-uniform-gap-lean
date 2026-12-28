module
public import YauGap.Rotation.ProfileTangentialDualLipMask

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure Real
open scoped ContDiff ENNReal Topology InnerProductSpace NNReal Classical
namespace YauGap.Rotation
open Geometry Hodge YauGap.Sampling
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem profileFarPrimalScaled_measurable {M P:Set V}(hM:Hypersurface M)
    {c weight t δ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {W:V→V}(hW:ContinuousOn W M):
    Measurable (profileFarPrimalScaled M P c weight t δ k W):=by
  have h:=profilePrimal_measurable_common hM (P:=P) (c:=c) hw ht htπ hI hW
    ((profileFarCutoff_smooth δ).continuous.measurable.comp (measurable_fst.inner measurable_snd))
  unfold profileFarPrimalScaled
  exact h

/-- Fixed-configuration uniform continuity of the true truncated signed
operator in its scalar source coefficient. This constant is used solely
to select approximants, never as a leading sequence bound. -/
theorem profileFarPrimal_uniform_coefficient {M O:Set V}(hM:Hypersurface M)
    {c weight t δ:ℝ}{k:ℝ→ℝ}(hc:0≤c)(hw:0<weight)(ht:0<t)(htπ:t≤π/2)(hδ:0<δ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    {W:V→V}(hW:ContinuousOn W M):
    ∃ C:ℝ,0≤C∧∀ a b:V→ℝ,ContinuousOn a M→ContinuousOn b M→∀ ε:ℝ,0≤ε→
      (∀y∈M,|a y-b y|≤ε)→
      (∫ x,‖profileFarPrimalScaled M univ c weight t δ k (fun y=>a y•W y) x‖^2∂
        (ENNReal.ofReal c•surfaceMeasure M).restrict O)≤
        2*(∫ x,‖profileFarPrimalScaled M univ c weight t δ k (fun y=>b y•W y) x‖^2∂
        (ENNReal.ofReal c•surfaceMeasure M).restrict O)+2*C*ε^2:=by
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
  let C₀:ℝ:=(B₀*μ.real univ)^2*ν.real univ
  have hC₀:0≤C₀:=by dsimp[C₀];positivity
  refine ⟨C₀,hC₀,?_⟩
  intro a b ha hb ε hε hDiff
  let A:=profileFarPrimalScaled M univ c weight t δ k (fun y=>a y•W y)
  let B':=profileFarPrimalScaled M univ c weight t δ k (fun y=>b y•W y)
  have hInt(s:V→ℝ)(hs:ContinuousOn s M)(x:V):Integrable (fun y=>s y•L x y) μ:=by
    have hC:ContinuousOn (L x) M:=(hφ.continuous.comp (innerSL ℝ x).continuous).continuousOn.smul
      (profileTangentialTransport_continuousOn x hW)
    have hc':ContinuousOn (fun y=>s y•L x y) M:=hs.smul hC
    have hh:IntegrableOn (fun y=>s y•L x y) M (surfaceMeasure M):=hc'.integrableOn_compact hM.1
    have hg:Integrable (fun y=>s y•L x y) (surfaceMeasure M):=by
      simpa only [IntegrableOn,surfaceMeasure,Measure.restrict_restrict hM.1.measurableSet,inter_self] using hh
    exact hg.smul_measure ENNReal.ofReal_ne_top
  have hEq(s:V→ℝ)(x:V):profileFarPrimalScaled M univ c weight t δ k (fun y=>s y•W y) x=
      ∫ y,s y•L x y∂μ:=by
    unfold profileFarPrimalScaled
    rw [Measure.restrict_univ]
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by
      dsimp [L,profileTangentialTransport]
      rw [real_inner_smul_right,mul_div_assoc,←smul_smul,←smul_sub,smul_smul,smul_smul]
      rw [mul_comm]
  have hAB(x:V)(hx:x∈M):‖A x-B' x‖≤ε*B₀*μ.real univ:=by
    rw [show A x=_ from hEq a x,show B' x=_ from hEq b x,←integral_sub (hInt a ha x) (hInt b hb x)]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _≤∫ y,ε*B₀∂μ:=by
        apply integral_mono_ae ((hInt a ha x).sub (hInt b hb x)).norm (integrable_const _)
        filter_upwards [hMμ] with y hy
        change ‖a y•L x y-b y•L x y‖≤ε*B₀
        rw [←sub_smul,norm_smul,Real.norm_eq_abs]
        exact mul_le_mul (hDiff y hy) (hN x y hx hy) (norm_nonneg _) hε
      _=_:=by rw [integral_const,smul_eq_mul];ring
  have hAme:Measurable A:=profileFarPrimalScaled_measurable hM hw ht htπ hI (ha.smul hW)
  have hBme:Measurable B':=profileFarPrimalScaled_measurable hM hw ht htπ hI (hb.smul hW)
  have hBound(s:V→ℝ)(hs:ContinuousOn s M):∃ D:ℝ,0≤D∧∀x∈M,
      ‖profileFarPrimalScaled M univ c weight t δ k (fun y=>s y•W y) x‖≤D:=by
    obtain ⟨D,hD⟩:=(hM.1.image_of_continuousOn hs.norm).bddAbove
    let D₀:=max 0 D*B₀
    refine ⟨D₀*μ.real univ,by dsimp[D₀];positivity,?_⟩
    intro x hx
    rw [hEq s x]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _≤∫ y,D₀∂μ:=by
        apply integral_mono_ae (hInt s hs x).norm (integrable_const _)
        filter_upwards [hMμ] with y hy
        rw [norm_smul]
        exact mul_le_mul ((hD ⟨y,hy,rfl⟩).trans (le_max_right _ _)) (hN x y hx hy) (norm_nonneg _) (le_max_left _ _)
      _=_:=by rw [integral_const,smul_eq_mul,mul_comm]
  obtain ⟨DA,hDA,hAb⟩:=hBound a ha
  obtain ⟨DB,hDB,hBb⟩:=hBound b hb
  have hAi:Integrable (fun x=>‖A x‖^2) ν:=by
    apply Integrable.of_bound (hAme.norm.pow_const 2).aestronglyMeasurable (DA^2)
    filter_upwards [hMν] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hAb x hx) 2
  have hBi:Integrable (fun x=>‖B' x‖^2) ν:=by
    apply Integrable.of_bound (hBme.norm.pow_const 2).aestronglyMeasurable (DB^2)
    filter_upwards [hMν] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hBb x hx) 2
  calc
    _≤∫ x,2*‖B' x‖^2+2*(ε*B₀*μ.real univ)^2∂ν:=by
      apply integral_mono_ae hAi ((hBi.const_mul 2).add (integrable_const _))
      filter_upwards [hMν] with x hx
      have h:=norm_add_le (A x-B' x) (B' x)
      rw [sub_add_cancel] at h
      have hh:‖A x‖≤ε*B₀*μ.real univ+‖B' x‖:=h.trans (add_le_add (hAB x hx) le_rfl)
      change ‖A x‖^2≤2*‖B' x‖^2+2*(ε*B₀*μ.real univ)^2
      exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans (by nlinarith [sq_nonneg (ε*B₀*μ.real univ-‖B' x‖)])
    _=_:=by
      rw [integral_add (hBi.const_mul 2) (integrable_const _),integral_const_mul,integral_const,smul_eq_mul]
      dsimp[C₀]
      ring

end YauGap.Rotation
