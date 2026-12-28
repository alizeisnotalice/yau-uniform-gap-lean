module
public import YauGap.Limit.ActualRotationOscillationProfiles
public import YauGap.Sampling.ProfileSampling

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators NNReal
open MeasureTheory Set Filter Metric Function Finset
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Contacts Normalization Rotation Hodge
  YauGap.Normal YauGap.Frequency
open MeasureTheory.Measure

variable {n:ℕ}
local notation "V" => E (n+2)
local notation "G₀" => orthogonalStabilizer (0:V)

def actualProfileCorrelation {ι:Type*}(J:Finset ι)(φ:ι→ℝ→ℝ)(a b:ℝ):ℝ:=
  ∑m∈J,φ m a*φ m b

theorem actualProfileCorrelation_bounds {ι:Type*}(J:Finset ι)(φ:ι→ℝ→ℝ)
    (hφ:∀j∈J,∀x,0≤φ j x)(hSq:∀x,∑j∈J,φ j x^2≤1)
    (a b:ℝ):
    0≤actualProfileCorrelation J φ a b∧actualProfileCorrelation J φ a b≤1:=by
  unfold actualProfileCorrelation
  refine ⟨sum_nonneg (fun j hj=>mul_nonneg (hφ j hj a) (hφ j hj b)),?_⟩
  calc
    _≤∑j∈J,(φ j a^2+φ j b^2)/2:=sum_le_sum fun j _=>by nlinarith[sq_nonneg (φ j a-φ j b)]
    _=((∑j∈J,φ j a^2)+(∑j∈J,φ j b^2))/2:=by rw[←sum_add_distrib,sum_div]
    _≤1:=by linarith[hSq a,hSq b]

theorem actualProfileCorrelation_zero {ι:Type*}(J:Finset ι)(φ:ι→ℝ→ℝ)
    {η a b:ℝ}(hWidth:∀j∈J,φ j a≠0→φ j b≠0→|a-b|≤η)
    (hMis:η < |b-a|):actualProfileCorrelation J φ a b=0:=by
  unfold actualProfileCorrelation
  apply Finset.sum_eq_zero
  intro j hj
  by_cases h:φ j a=0
  · rw[h,zero_mul]
  · have he:φ j b=0:=by
      by_contra! h'
      exact (not_le_of_gt hMis) ((abs_sub_comm a b) ▸ hWidth j hj h h')
    rw[he,mul_zero]

theorem actualProfileCorrelation_measurable {ι:Type*}(J:Finset ι)(φ:ι→ℝ→ℝ)
    (hφ:∀j∈J,ContDiff ℝ ∞ (φ j)):
    Measurable (fun p:ℝ×ℝ=>actualProfileCorrelation J φ p.1 p.2):=by
  unfold actualProfileCorrelation
  exact Finset.measurable_sum J fun j hj=>((hφ j hj).continuous.measurable.comp measurable_fst).mul
    ((hφ j hj).continuous.measurable.comp measurable_snd)

/-- Genuine profile correlation with the actual rotated cutoff and
actual short Haar law. Center trace f and rotated ambient w remain
separate; no averaging over an unrelated measure is introduced. -/
def actualProfileSampleAt {ι:Type*}(μ:Measure G₀)(t:ℝ)(χ w f:V→ℝ)
    (J:Finset ι)(φ:ι→ℝ→ℝ)(y:V):ℝ:=
  ∫ U,χ y*χ (stabilizerValue 0 U y)*
    actualProfileCorrelation J φ (f y) (w (stabilizerValue 0 U y))∂shortHaarProbability μ t

theorem actualProfileSampleAt_measurable {ι:Type*}(μ:Measure G₀)[IsProbabilityMeasure μ]
    {t:ℝ}(hB:MeasurableSet (shortRotationBall V t))(hBt:μ (shortRotationBall V t)≠0)
    {χ w f:V→ℝ}(hχ:Measurable χ)(hw:Measurable w)(hf:Measurable f)
    (J:Finset ι)(φ:ι→ℝ→ℝ)(hφ:∀j∈J,ContDiff ℝ ∞ (φ j)):
    Measurable (actualProfileSampleAt μ t χ w f J φ):=by
  let m:=shortHaarProbability μ t
  letI:IsProbabilityMeasure m:=shortHaarProbability_isProbability μ hB hBt
  have hMove:Measurable (fun p:V×G₀=>stabilizerValue 0 p.2 p.1):=
    ((isometry_stabilizerValue (0:V)).continuous.comp continuous_snd |>.clm_apply continuous_fst).measurable
  have hC:Measurable (fun p:V×G₀=>actualProfileCorrelation J φ (f p.1)
      (w (stabilizerValue 0 p.2 p.1))):=
    (actualProfileCorrelation_measurable J φ hφ).comp
      ((hf.comp measurable_fst).prodMk (hw.comp hMove))
  have hm:Measurable (fun p:V×G₀=>χ p.1*χ (stabilizerValue 0 p.2 p.1)*
    actualProfileCorrelation J φ (f p.1) (w (stabilizerValue 0 p.2 p.1))):=
    ((hχ.comp measurable_fst).mul (hχ.comp hMove)).mul hC
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem actualProfileSampleAt_bounds {ι:Type*}(μ:Measure G₀)[IsProbabilityMeasure μ]
    {t:ℝ}(hB:MeasurableSet (shortRotationBall V t))(hBt:μ (shortRotationBall V t)≠0)
    {χ w f:V→ℝ}(hχ:∀y,χ y∈Icc (0:ℝ) 1)
    (J:Finset ι)(φ:ι→ℝ→ℝ)(hφ:∀j∈J,∀x,0≤φ j x)(hSq:∀x,∑j∈J,φ j x^2≤1)(y:V):
    0≤actualProfileSampleAt μ t χ w f J φ y∧actualProfileSampleAt μ t χ w f J φ y≤1:=by
  let m:=shortHaarProbability μ t
  letI:IsProbabilityMeasure m:=shortHaarProbability_isProbability μ hB hBt
  let F: G₀→ℝ:=fun U=>χ y*χ (stabilizerValue 0 U y)*
    actualProfileCorrelation J φ (f y) (w (stabilizerValue 0 U y))
  have hF (U:G₀):0≤F U∧F U≤1:=by
    obtain ⟨hc0,hc1⟩:=actualProfileCorrelation_bounds J φ hφ hSq (f y) (w (stabilizerValue 0 U y))
    dsimp[F]
    have hProd:0≤χ y*χ (stabilizerValue 0 U y):=mul_nonneg (hχ y).1 (hχ _).1
    have hProd1:χ y*χ (stabilizerValue 0 U y)≤1:=
      (mul_le_of_le_one_right (hχ y).1 (hχ _).2).trans (hχ y).2
    exact ⟨mul_nonneg hProd hc0,(mul_le_of_le_one_right hProd hc1).trans hProd1⟩
  refine ⟨integral_nonneg fun U=>(hF U).1,?_⟩
  have h:=norm_integral_le_of_norm_le_const (μ:=m) (ae_of_all _ fun U=>by
    rw[Real.norm_eq_abs,abs_of_nonneg (hF U).1];exact (hF U).2)
  rw[Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun U=>(hF U).1)] at h
  change (∫ U,F U∂m)≤1
  simpa only[Measure.real,measure_univ,ENNReal.toReal_one,mul_one] using h

/-- Actual rotated cutoff replacement for the genuine short Haar
correlation. The cutoff comparison only needs to hold for a nonzero
center cutoff on the sphere and genuine short rotations. -/
theorem actualProfileSampleAt_rotation_le {ι:Type*}(μ:Measure G₀)[IsProbabilityMeasure μ]
    {b r err:ℝ}(hb:0<b)(hr:0<r)(herr:0≤err)
    (hB:MeasurableSet (shortRotationBall V (b*r)))(hBt:μ (shortRotationBall V (b*r))≠0)
    {χ w f:V→ℝ}(hχ:Measurable χ)(hχRange:∀y,χ y∈Icc (0:ℝ) 1)
    (hw:Measurable w)(J:Finset ι)(φ:ι→ℝ→ℝ)
    (hSmooth:∀j∈J,ContDiff ℝ ∞ (φ j))
    (hφ:∀j∈J,∀x,0≤φ j x)(hSq:∀x,∑j∈J,φ j x^2≤1)
    {η:ℝ}(hWidth:∀j∈J,∀u v,φ j u≠0→φ j v≠0→|u-v|≤η)
    {y:V}
    (hShift:χ y≠0→∀U∈shortRotationBall V (b*r),χ (stabilizerValue 0 U y)≤χ y+err*b):
    actualProfileSampleAt μ (b*r) χ w f J φ y≤
      χ y^2*(1-actualRotationMismatch μ (b*r) η w f y)+err*b*χ y:=by
  by_cases hy:χ y=0
  · simp[actualProfileSampleAt,hy]
  let m:=shortHaarProbability μ (b*r)
  letI:IsProbabilityMeasure m:=shortHaarProbability_isProbability μ hB hBt
  let F: G₀→ℝ:=fun U=>actualProfileCorrelation J φ (f y) (w (stabilizerValue 0 U y))
  let Ebad:Set G₀:={U|η < |w (stabilizerValue 0 U y)-f y|}
  have hMove:Measurable (fun U:G₀=>stabilizerValue 0 U y):=
    ((isometry_stabilizerValue (0:V)).continuous.clm_apply continuous_const).measurable
  have hD:Measurable (fun U:G₀=>w (stabilizerValue 0 U y)-f y):=(hw.comp hMove).sub measurable_const
  have hE:MeasurableSet Ebad:=measurableSet_lt measurable_const (continuous_abs.measurable.comp hD)
  have hFm:Measurable F:=(actualProfileCorrelation_measurable J φ hSmooth).comp
    (measurable_const.prodMk (hw.comp hMove))
  have hF (U:G₀):0≤F U∧F U≤1:=
    actualProfileCorrelation_bounds J φ hφ hSq _ _
  have hFzero (U:G₀)(hU:U∈Ebad):F U=0:=
    actualProfileCorrelation_zero J φ (fun j hj=>hWidth j hj _ _) hU
  have hA:∀ᵐ U∂m,χ (stabilizerValue 0 U y)≤χ y+err*b:=
    (Measure.ae_smul_measure (ae_restrict_mem hB) _).mono (hShift hy)
  have hint:Integrable (fun U:G₀=>χ y*χ (stabilizerValue 0 U y)*F U) m:=by
    apply Integrable.of_bound (((measurable_const.mul (hχ.comp hMove)).mul hFm)).aestronglyMeasurable 1
    apply ae_of_all
    intro U
    change ‖χ y*χ (stabilizerValue 0 U y)*F U‖≤1
    have hProd:0≤χ y*χ (stabilizerValue 0 U y):=mul_nonneg (hχRange y).1 (hχRange _).1
    rw[Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hProd (hF U).1)]
    exact (mul_le_of_le_one_right hProd (hF U).2).trans
      ((mul_le_of_le_one_right (hχRange y).1 (hχRange _).2).trans (hχRange y).2)
  have he:=rotation_correlation_integral_le m Ebad hE (fun U=>χ (stabilizerValue 0 U y)) F
    (hχRange y).1 (mul_nonneg herr hb.le) hA hF hFzero hint
  change actualProfileSampleAt μ (b*r) χ w f J φ y≤
    χ y^2*(1-actualRotationMismatch μ (b*r) η w f y)+χ y*(err*b) at he
  exact he.trans_eq (by ring)

end YauGap.Limit
