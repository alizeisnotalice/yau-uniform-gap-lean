module
public import YauGap.Limit.ActualRotationSamplingCorrelation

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

/-- Each individual nonnegative profile is at most one under the
genuine finite squared-list bound. -/
theorem actual_profile_le_one {ι:Type*}(J:Finset ι)(φ:ι→ℝ→ℝ)
    (hφ:∀j∈J,∀x,0≤φ j x)(hSq:∀x,∑j∈J,φ j x^2≤1)
    {j:ι}(hj:j∈J)(x:ℝ):φ j x≤1:=by
  have h:φ j x^2≤∑m∈J,φ m x^2:=single_le_sum (fun m _=>sq_nonneg (φ m x)) hj
  nlinarith[h.trans (hSq x),hφ j hj x]

/-- The actual single-profile sampled product, before summing profiles.
This is literally G(y) times the true Haar average of the rotated
χ Φ(w), as in the original sampling inequality. -/
def actualProfileSingleAt (μ:Measure G₀)(t:ℝ)(χ w f:V→ℝ)(φ:ℝ→ℝ)(y:V):ℝ:=
  (χ y*φ (f y))*(∫U,χ (stabilizerValue 0 U y)*φ (w (stabilizerValue 0 U y))∂shortHaarProbability μ t)

theorem actualProfileSingleAt_measurable (μ:Measure G₀)[IsProbabilityMeasure μ]
    {t:ℝ}(hB:MeasurableSet (shortRotationBall V t))(hBt:μ (shortRotationBall V t)≠0)
    {χ w f:V→ℝ}(hχ:Measurable χ)(hw:Measurable w)(hf:Measurable f)
    {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ):
    Measurable (actualProfileSingleAt μ t χ w f φ):=by
  let m:=shortHaarProbability μ t
  letI:IsProbabilityMeasure m:=shortHaarProbability_isProbability μ hB hBt
  have hMove:Measurable (fun p:V×G₀=>stabilizerValue 0 p.2 p.1):=
    (((isometry_stabilizerValue (0:V)).continuous.comp continuous_snd).clm_apply continuous_fst).measurable
  have hφm:Measurable φ:=hφ.continuous.measurable
  have hI:Measurable (fun p:V×G₀=>χ (stabilizerValue 0 p.2 p.1)*φ (w (stabilizerValue 0 p.2 p.1))):=
    (hχ.comp hMove).mul (hφm.comp (hw.comp hMove))
  exact (hχ.mul (hφm.comp hf)).mul hI.stronglyMeasurable.integral_prod_right'.measurable

theorem actualProfileSingleAt_bounds (μ:Measure G₀)[IsProbabilityMeasure μ]
    {t:ℝ}(hB:MeasurableSet (shortRotationBall V t))(hBt:μ (shortRotationBall V t)≠0)
    {χ w f:V→ℝ}(hχ:∀y,χ y∈Icc (0:ℝ) 1)
    {φ:ℝ→ℝ}(hφ:∀x,φ x∈Icc (0:ℝ) 1)(y:V):
    0≤actualProfileSingleAt μ t χ w f φ y∧actualProfileSingleAt μ t χ w f φ y≤1:=by
  let m:=shortHaarProbability μ t
  letI:IsProbabilityMeasure m:=shortHaarProbability_isProbability μ hB hBt
  let A:G₀→ℝ:=fun U=>χ (stabilizerValue 0 U y)*φ (w (stabilizerValue 0 U y))
  have hA (U:G₀):0≤A U∧A U≤1:=
    ⟨mul_nonneg (hχ _).1 (hφ _).1,
      (mul_le_of_le_one_right (hχ _).1 (hφ _).2).trans (hχ _).2⟩
  have h0:0≤∫ U,A U∂m:=integral_nonneg fun U=>(hA U).1
  have h1:(∫ U,A U∂m)≤1:=by
    have h:=norm_integral_le_of_norm_le_const (μ:=m) (ae_of_all _ fun U=>by
      rw[Real.norm_eq_abs,abs_of_nonneg (hA U).1];exact (hA U).2)
    rw[Real.norm_eq_abs,abs_of_nonneg h0] at h
    simpa only[Measure.real,measure_univ,ENNReal.toReal_one,mul_one] using h
  change 0≤(χ y*φ (f y))*(∫ U,A U∂m)∧(χ y*φ (f y))*(∫ U,A U∂m)≤1
  have hP:0≤χ y*φ (f y):=mul_nonneg (hχ y).1 (hφ _).1
  exact ⟨mul_nonneg hP h0,(mul_le_of_le_one_right hP h1).trans
    ((mul_le_of_le_one_right (hχ y).1 (hφ _).2).trans (hχ y).2)⟩

/-- The finite profile list can be summed either before or after the
genuine short Haar average. All actual integrability obligations are
verified using the true probability and bounded smooth profiles. -/
theorem actualProfileSampleAt_eq_sum {ι:Type*}(μ:Measure G₀)[IsProbabilityMeasure μ]
    {t:ℝ}(hB:MeasurableSet (shortRotationBall V t))(hBt:μ (shortRotationBall V t)≠0)
    {χ w f:V→ℝ}(hχ:Measurable χ)(hχRange:∀y,χ y∈Icc (0:ℝ) 1)(hw:Measurable w)
    (J:Finset ι)(φ:ι→ℝ→ℝ)(hSmooth:∀j∈J,ContDiff ℝ ∞ (φ j))
    (hφ:∀j∈J,∀x,0≤φ j x)(hSq:∀x,∑j∈J,φ j x^2≤1)(y:V):
    actualProfileSampleAt μ t χ w f J φ y=∑j∈J,actualProfileSingleAt μ t χ w f (φ j) y:=by
  let m:=shortHaarProbability μ t
  letI:IsProbabilityMeasure m:=shortHaarProbability_isProbability μ hB hBt
  let A (j:ι)(U:G₀):ℝ:=χ (stabilizerValue 0 U y)*φ j (w (stabilizerValue 0 U y))
  let F (j:ι)(U:G₀):ℝ:=(χ y*φ j (f y))*A j U
  have hMove:Measurable (fun U:G₀=>stabilizerValue 0 U y):=
    ((isometry_stabilizerValue (0:V)).continuous.clm_apply continuous_const).measurable
  have hint (j:ι)(hj:j∈J):Integrable (F j) m:=by
    have hm:Measurable (A j):=(hχ.comp hMove).mul ((hSmooth j hj).continuous.measurable.comp (hw.comp hMove))
    apply Integrable.of_bound (measurable_const.mul hm).aestronglyMeasurable 1
    apply ae_of_all
    intro U
    have hP:0≤χ y*φ j (f y):=mul_nonneg (hχRange y).1 (hφ j hj _)
    have hP1:χ y*φ j (f y)≤1:=
      (mul_le_of_le_one_right (hχRange y).1 (actual_profile_le_one J φ hφ hSq hj _)).trans (hχRange y).2
    have hA0:0≤A j U:=mul_nonneg (hχRange _).1 (hφ j hj _)
    have hA1:A j U≤1:=
      (mul_le_of_le_one_right (hχRange _).1 (actual_profile_le_one J φ hφ hSq hj _)).trans (hχRange _).2
    change ‖(χ y*φ j (f y))*A j U‖≤1
    rw[Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hP hA0)]
    exact (mul_le_of_le_one_right hP hA1).trans hP1
  have he:(fun U:G₀=>χ y*χ (stabilizerValue 0 U y)*
      actualProfileCorrelation J φ (f y) (w (stabilizerValue 0 U y)))=fun U=>∑j∈J,F j U:=by
    funext U
    unfold actualProfileCorrelation
    rw[mul_sum]
    apply sum_congr rfl
    intro j hj
    unfold F A
    ring
  unfold actualProfileSampleAt
  rw[he,integral_finsetSum J hint]
  apply sum_congr rfl
  intro j hj
  unfold F actualProfileSingleAt
  rw[integral_const_mul]

/-- Literal two profile-list sums in the sampling inequality (6.5). -/
def actualProfileSamplingLHS {ι:Type*}(Q:PhysicalNormalSequence n)
    (I:ℕ→Finset ℤ)(χ:ℕ→ℤ→V→ℝ)(J:Finset ι)(φ:ι→ℝ→ℝ)(i:ℕ):ℝ:=
  ∑j∈I i,∑m∈J,∫y,(χ i j y*φ m (Q.f i y))^2∂Q.area i

def actualProfileSamplingRHS {ι:Type*}(Q:PhysicalNormalSequence n)(μ:Measure G₀)
    (I:ℕ→Finset ℤ)(r:ℕ→ℤ→ℝ)(χ:ℕ→ℤ→V→ℝ)(J:Finset ι)(φ:ι→ℝ→ℝ)(b:ℝ)(i:ℕ):ℝ:=
  ∑j∈I i,∑m∈J,∫y,actualProfileSingleAt μ (b*r i j) (χ i j) (Q.A i).value (Q.f i) (φ m) y∂Q.area i

end YauGap.Limit
