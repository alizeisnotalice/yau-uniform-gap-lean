module
public import YauGap.Rotation.ProfileTangentialDualGrowth

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal Classical
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem profileFullPrimalScaled_norm_bound {M P Q:Set V}(hM:Hypersurface M)(hP:MeasurableSet P)
    (hn:2≤n)
    {c weight t δ D κ C:ℝ}{k:ℝ→ℝ}(hc:0<c)(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hδ:0<δ)(hD:0≤D)(hκ:0≤κ)(hC:0≤C)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    {W:V→V}(hW:ContinuousOn W M)
    (hRow:∀ x s,0<s→s≤max t (2*δ)→((ENNReal.ofReal c•surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n))
    (hCol:∀ y s,0<s→s≤2*δ→((ENNReal.ofReal c•surfaceMeasure M).restrict Q) (ball y s)≤ENNReal.ofReal (C*s^n))
    (hSupp:∀ y∈M,y∉P→W y=0)
    (hFC:ContDiff ℝ 1 (profileFarPrimalScaled M univ c weight t δ k W)):
    (∫ x,‖profileFullPrimalScaled M P c weight t k W x‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict Q)≤
      2*(((3*D)^2*(4*(2:ℝ)^(n-1)*δ)^2*κ*C)*(∫ y,‖W y‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict P))+
      2*(∫ x,‖profileFarPrimalScaled M univ c weight t δ k W x‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict Q):=by
  let μ:Measure V:=(ENNReal.ofReal c•surfaceMeasure M).restrict Q
  let U:=profileFullPrimalScaled M P c weight t k W
  let V₁:=profileNearPrimalScaled M P c weight t δ k W
  let V₂:=profileFarPrimalScaled M univ c weight t δ k W
  obtain ⟨hi,hb⟩:=profileNearPrimalScaled_schur_real hM hn hc hw ht htπ hδ hD hκ hC hI hK hW hRow hCol
  have hj:Integrable (fun x=>‖V₂ x‖^2) μ:=
    ((surface_integrable_of_continuousOn hM (hFC.continuous.norm.pow 2).continuousOn).smul_measure ENNReal.ofReal_ne_top).restrict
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
          hFC.continuous.aestronglyMeasurable).congr (he.mono fun _ hx=>hx.symm)
      exact hUM.norm.pow 2
    · filter_upwards [hle] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hx
  calc
    _≤∫ x,2*‖V₁ x‖^2+2*‖V₂ x‖^2∂μ:=integral_mono_ae hUi hm hle
    _=2*(∫ x,‖V₁ x‖^2∂μ)+2*(∫ x,‖V₂ x‖^2∂μ):=by
      rw [integral_add (hi.const_mul 2) (hj.const_mul 2),integral_const_mul,integral_const_mul]
    _≤_:=add_le_add (mul_le_mul_of_nonneg_left hb (by norm_num : 0≤(2:ℝ))) le_rfl

/-- The truncation width is removed only after the sequence limit. -/
theorem profile_near_far_limit {A:ℕ→ℝ}{C b:ℝ}(hC:0≤C)(hb:0<b)
    (hA:∀i,0≤A i)
    (h:∀ε,0<ε→ε≤1→ε≤b→∃B:ℕ→ℝ,Tendsto B atTop (𝓝 0)∧∀i,A i≤C*ε^2+2*B i):
    Tendsto A atTop (𝓝 0):=by
  apply Metric.tendsto_nhds.mpr
  intro a ha
  let ε:=min (min 1 b) (Real.sqrt (a/(4*(C+1))))
  have hε:0<ε:=lt_min (lt_min zero_lt_one hb) (Real.sqrt_pos.2 (by positivity))
  have hε1:ε≤1:=(min_le_left _ _).trans (min_le_left _ _)
  have hεb:ε≤b:=(min_le_left _ _).trans (min_le_right _ _)
  have hsmall:C*ε^2≤a/4:=by
    have hh:=pow_le_pow_left₀ hε.le (min_le_right (min 1 b) (Real.sqrt (a/(4*(C+1))))) 2
    rw [Real.sq_sqrt (by positivity)] at hh
    refine (mul_le_mul_of_nonneg_left hh hC).trans ?_
    apply (le_div_iff₀ (by norm_num:0<(4:ℝ))).2
    have hpos:0<4*(C+1):=by positivity
    field_simp [hpos.ne']
    linarith
  obtain ⟨B,hB,hAB⟩:=h ε hε hε1 hεb
  filter_upwards [(Metric.tendsto_nhds.mp hB (a/4) (by positivity))] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hA i)]
  rw [Real.dist_eq,sub_zero] at hi
  linarith [hAB i,hsmall,le_abs_self (B i)]

end YauGap.Rotation
