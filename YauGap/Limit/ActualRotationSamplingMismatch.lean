module
public import YauGap.Limit.ActualRotationSamplingSum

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

private theorem actual_integrable_Icc01 {X:Type*}[MeasurableSpace X](ν:Measure X)[IsFiniteMeasure ν]
    {v:X→ℝ}(hm:Measurable v)(hRange:∀x,0≤v x∧v x≤1):Integrable v ν:=by
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  exact ae_of_all _ fun x=>by rw[Real.norm_eq_abs,abs_of_nonneg (hRange x).1];exact (hRange x).2

/-- Literal finite sampling (6.5) gives the actual mismatch integral
(6.6) for this fixed profile list. True support band normalizes the
unrotated list; true normalized Haar and the rotated-cutoff control
give the only replacement error, independent of the profile list. -/
theorem actual_profile_sampling_to_mismatch_fixed {ι:Type*}
    (Q:PhysicalNormalSequence n)(μ:Measure G₀)[IsProbabilityMeasure μ]
    (I:ℕ→Finset ℤ)(r:ℕ→ℤ→ℝ)(χ:ℕ→ℤ→V→ℝ)(J:Finset ι)(φ:ι→ℝ→ℝ)
    {b η err sampErr:ℝ}(hb:0<b)(herr:0≤err)(i:ℕ)
    (hR:∀j∈I i,0<r i j)
    (hLaw:∀j∈I i,MeasurableSet (shortRotationBall V (b*r i j))∧
      μ (shortRotationBall V (b*r i j))≠0)
    (hχ:∀j∈I i,Measurable (χ i j)∧∀y,χ i j y∈Icc (0:ℝ) 1)
    (hSmooth:∀m∈J,ContDiff ℝ ∞ (φ m))
    (hφ:∀m∈J,∀x,0≤φ m x)(hSq:∀x,∑m∈J,φ m x^2≤1)
    (hBand:∀j∈I i,∀ᵐ y∂Q.area i,χ i j y≠0→∑m∈J,φ m (Q.f i y)^2=1)
    (hWidth:∀m∈J,∀u v,φ m u≠0→φ m v≠0→|u-v|≤η)
    (hShift:∀j∈I i,∀ᵐ y∂Q.area i,χ i j y≠0→∀U∈shortRotationBall V (b*r i j),
      χ i j (stabilizerValue 0 U y)≤χ i j y+err*b)
    (hSamp:actualProfileSamplingLHS Q I χ J φ i≤
      actualProfileSamplingRHS Q μ I r χ J φ b i+sampErr):
    actualMismatchSum Q μ I r χ b η i≤sampErr+err*b*(∑j∈I i,∫y,χ i j y∂Q.area i):=by
  classical
  letI:IsFiniteMeasure (Q.area i):=Q.area_finite i
  let w:V→ℝ:=(Q.A i).value
  let f:V→ℝ:=Q.f i
  have hw:Measurable w:=(Q.A i).measurable_value
  have hf:Measurable f:=(Q.hf i).continuous.measurable
  have hPr (m:ι)(hm:m∈J)(x:ℝ):φ m x∈Icc (0:ℝ) 1:=
    ⟨hφ m hm x,actual_profile_le_one J φ hφ hSq hm x⟩
  let sample (j:ℤ)(y:V):ℝ:=actualProfileSampleAt μ (b*r i j) (χ i j) w f J φ y
  let mis (j:ℤ)(y:V):ℝ:=actualRotationMismatch μ (b*r i j) η w f y
  have hCut (j:ℤ)(hj:j∈I i):Integrable (χ i j) (Q.area i):=
    actual_integrable_Icc01 _ (hχ j hj).1 (hχ j hj).2
  have hSquare (j:ℤ)(hj:j∈I i):Integrable (fun y=>χ i j y^2) (Q.area i):=
    actual_integrable_Icc01 _ ((hχ j hj).1.pow_const (2:ℕ)) fun y=>⟨sq_nonneg _,
      by nlinarith[((hχ j hj).2 y).1,((hχ j hj).2 y).2]⟩
  have hSample (j:ℤ)(hj:j∈I i):Integrable (sample j) (Q.area i):=
    actual_integrable_Icc01 _ (actualProfileSampleAt_measurable μ (hLaw j hj).1 (hLaw j hj).2
      (hχ j hj).1 hw hf J φ hSmooth)
      (actualProfileSampleAt_bounds μ (hLaw j hj).1 (hLaw j hj).2 (hχ j hj).2 J φ hφ hSq)
  have hMis (j:ℤ)(hj:j∈I i):Integrable (fun y=>χ i j y^2*mis j y) (Q.area i):=by
    have hM:=actualRotationMismatch_measurable μ (hLaw j hj).1 (hLaw j hj).2 η hw hf
    have hm:Measurable (fun y=>χ i j y^2*mis j y):=((hχ j hj).1.pow_const (2:ℕ)).mul hM
    apply actual_integrable_Icc01 _ hm
    intro y
    have h0:0≤mis j y:=actualRotationMismatch_nonneg μ _ _ _ _ _
    have h1:mis j y≤1:=actualRotationMismatch_le_one μ (hLaw j hj).1 (hLaw j hj).2 η w f y
    have hC:χ i j y^2≤1:=by nlinarith[((hχ j hj).2 y).1,((hχ j hj).2 y).2]
    exact ⟨mul_nonneg (sq_nonneg _) h0,(mul_le_of_le_one_right (sq_nonneg _) h1).trans hC⟩
  have hLHS:actualProfileSamplingLHS Q I χ J φ i=∑j∈I i,∫y,χ i j y^2∂Q.area i:=by
    unfold actualProfileSamplingLHS
    apply sum_congr rfl
    intro j hj
    have hInt (m:ι)(hm:m∈J):Integrable (fun y=>(χ i j y*φ m (f y))^2) (Q.area i):=by
      apply actual_integrable_Icc01 _ (((hχ j hj).1.mul ((hSmooth m hm).continuous.measurable.comp hf)).pow_const (2:ℕ))
      intro y
      have hp0:0≤χ i j y*φ m (f y):=mul_nonneg ((hχ j hj).2 y).1 (hφ m hm _)
      have hp1:χ i j y*φ m (f y)≤1:=
        (mul_le_of_le_one_right ((hχ j hj).2 y).1 (actual_profile_le_one J φ hφ hSq hm _)).trans ((hχ j hj).2 y).2
      change 0≤(χ i j y*φ m (f y))^2∧(χ i j y*φ m (f y))^2≤1
      exact ⟨sq_nonneg _,pow_le_one₀ hp0 hp1⟩
    rw[←integral_finsetSum J hInt]
    apply integral_congr_ae
    filter_upwards[hBand j hj] with y hy
    change (∑m∈J,(χ i j y*φ m (f y))^2)=χ i j y^2
    by_cases h:χ i j y=0
    · simp[h]
    · simp only[mul_pow,←mul_sum]
      rw[hy h,mul_one]
  have hRHS:actualProfileSamplingRHS Q μ I r χ J φ b i=∑j∈I i,∫y,sample j y∂Q.area i:=by
    unfold actualProfileSamplingRHS
    apply sum_congr rfl
    intro j hj
    have hInt (m:ι)(hm:m∈J):Integrable (actualProfileSingleAt μ (b*r i j) (χ i j) w f (φ m)) (Q.area i):=
      actual_integrable_Icc01 _ (actualProfileSingleAt_measurable μ (hLaw j hj).1 (hLaw j hj).2
        (hχ j hj).1 hw hf (hSmooth m hm))
        (actualProfileSingleAt_bounds μ (hLaw j hj).1 (hLaw j hj).2 (hχ j hj).2 (hPr m hm))
    rw[←integral_finsetSum J hInt]
    apply integral_congr_ae
    exact ae_of_all _ fun y=>(actualProfileSampleAt_eq_sum μ (hLaw j hj).1 (hLaw j hj).2
      (hχ j hj).1 (hχ j hj).2 hw J φ hSmooth hφ hSq y).symm
  rw[hLHS,hRHS] at hSamp
  have hRot (j:ℤ)(hj:j∈I i):∀ᵐ y∂Q.area i,
      sample j y≤χ i j y^2*(1-mis j y)+err*b*χ i j y:=by
    filter_upwards[hShift j hj] with y hy
    exact actualProfileSampleAt_rotation_le μ hb (hR j hj) herr (hLaw j hj).1 (hLaw j hj).2
      (hχ j hj).1 (hχ j hj).2 hw J φ hSmooth hφ hSq hWidth hy
  exact weighted_mismatch_le_of_sampling (I i) (Q.area i) (χ i) mis sample (err*b) sampErr
    hCut hSquare hSample hMis hRot hSamp

end YauGap.Limit
