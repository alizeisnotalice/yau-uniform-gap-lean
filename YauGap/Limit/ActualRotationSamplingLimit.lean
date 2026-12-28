module
public import YauGap.Limit.ActualRotationSamplingMismatch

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

/-- Literal fixed-profile sampling statement (6.5). All profiles and the
rotation fraction b are fixed before taking the sequence limit. The
leading constant is independent of the list, even when its derivative
bounds grow. The vanishing error can depend on the fixed list and b. -/
def ActualProfileSamplingEstimate (Q:PhysicalNormalSequence n)(μ:Measure G₀)
    (I:ℕ→Finset ℤ)(r:ℕ→ℤ→ℝ)(χ:ℕ→ℤ→V→ℝ):Prop:=
  ∃C b₀:ℝ,0≤C∧0<b₀∧∀ b,0<b→b≤b₀→∀(J:Finset ℝ)(φ:ℝ→ℝ→ℝ),
    (∀j∈J,ContDiff ℝ ∞ (φ j)∧HasCompactSupport (φ j)∧∀x,0≤φ j x)→
    (∀x,∑j∈J,φ j x^2≤1)→
    ∃e:ℕ→ℝ,Tendsto e atTop (𝓝 0)∧
      ∀ᶠ i in atTop,actualProfileSamplingLHS Q I χ J φ i≤
        actualProfileSamplingRHS Q μ I r χ J φ b i+C*b+e i

/-- Complete true fixed-list sampling-to-mismatch bridge (6.6).
For each fixed b and η the actual finite smooth profile list is chosen
before applying (6.5), not varied with i. No bound on the number of
profiles or derivatives is introduced into the leading constant. -/
theorem actualProfileSampling_to_mismatch (Q:PhysicalNormalSequence n)
    (μ:Measure G₀)[IsHaarMeasure μ][IsProbabilityMeasure μ]
    (I:ℕ→Finset ℤ)(r:ℕ→ℤ→ℝ)(χ:ℕ→ℤ→V→ℝ)
    (hScale:∀ᶠ i in atTop,∀j∈I i,0<r i j∧r i j≤1)
    (hχ:∀ᶠ i in atTop,∀j∈I i,Measurable (χ i j)∧∀y,χ i j y∈Icc (0:ℝ) 1)
    (hBand:∀ᶠ i in atTop,∀j∈I i,∀y∈Q.M i,χ i j y≠0→Q.f i y∈Icc (1/4:ℝ) 4)
    {A Cshift bshift:ℝ}(hA:0≤A)(hCshift:0≤Cshift)(hbshift:0<bshift)
    (hMass:∀ᶠ i in atTop,(∑j∈I i,∫y,χ i j y∂Q.area i)≤A)
    (hShift:∀b,0<b→b≤bshift→∀ᶠ i in atTop,∀j∈I i,∀y∈Q.M i,
      χ i j y≠0→∀U∈shortRotationBall V (b*r i j),
        χ i j (stabilizerValue 0 U y)≤χ i j y+Cshift*b)
    (hSampling:ActualProfileSamplingEstimate Q μ I r χ):
    ∃C b₁:ℝ,0≤C∧0<b₁∧∀ b,0<b→b≤b₁→∀η,0<η→
      IsBoundedUnder (·≤·) atTop (actualMismatchSum Q μ I r χ b η)∧
      limsup (actualMismatchSum Q μ I r χ b η) atTop≤C*b:=by
  obtain ⟨C,b₀,hC,hb₀,hSamp⟩:=hSampling
  obtain ⟨δH,cH,CH,hδH,hcH,hCH,hHaar⟩:=shortRotationBall_haar_mass n
    (EuclideanSpace.basisFun (Fin (n+2)) ℝ) (μ:=μ)
  let b₁:=min b₀ (min bshift (δH/2))
  have hb₁:0<b₁:=lt_min hb₀ (lt_min hbshift (half_pos hδH))
  refine ⟨C+Cshift*A,b₁,by positivity,hb₁,?_⟩
  intro b hb hb₁' η hη
  have hb0:b≤b₀:=hb₁'.trans (min_le_left _ _)
  have hbS:b≤bshift:=hb₁'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbδ:b≤δH/2:=hb₁'.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨J,φ,hφ,hSq,hOne,hWidth⟩:=exists_actual_short_value_profiles
    (show (1/4:ℝ)≤4 by norm_num) hη
  obtain ⟨e,he,hSample⟩:=hSamp b hb hb0 J φ hφ hSq
  have hPoint:∀ᶠ i in atTop,actualMismatchSum Q μ I r χ b η i≤(C+Cshift*A)*b+e i:=by
    filter_upwards[hScale,hχ,hBand,hMass,hShift b hb hbS,hSample] with i hR hChi hB hMass' hShift' hS
    have hLaw (j:ℤ)(hj:j∈I i):MeasurableSet (shortRotationBall V (b*r i j))∧
        μ (shortRotationBall V (b*r i j))≠0:=by
      have ht:0<b*r i j:=mul_pos hb (hR j hj).1
      have htr:b*r i j≤b:=mul_le_of_le_one_right hb.le (hR j hj).2
      have htd:b*r i j<δH:=htr.trans_lt (hbδ.trans_lt (by linarith))
      obtain ⟨hM,hPos,_⟩:=hHaar _ ht htd
      refine ⟨hM,?_⟩
      intro hZero
      rw[hZero,ENNReal.toReal_zero] at hPos
      exact (not_le_of_gt (mul_pos hcH (pow_pos ht _))) hPos
    have hAEM:∀ᵐ y∂Q.area i,y∈Q.M i:=
      Measure.ae_smul_measure (ae_restrict_mem (Q.hM i).1.measurableSet) _
    have hON (j:ℤ)(hj:j∈I i):∀ᵐ y∂Q.area i,χ i j y≠0→∑m∈J,φ m (Q.f i y)^2=1:=
      hAEM.mono fun y hy h=>hOne _ (hB j hj y hy h)
    have hSH (j:ℤ)(hj:j∈I i):∀ᵐ y∂Q.area i,χ i j y≠0→
        ∀U∈shortRotationBall V (b*r i j),χ i j (stabilizerValue 0 U y)≤χ i j y+Cshift*b:=
      hAEM.mono fun y hy=>hShift' j hj y hy
    have hS':actualProfileSamplingLHS Q I χ J φ i≤
      actualProfileSamplingRHS Q μ I r χ J φ b i+(C*b+e i):=by linarith
    have hh:=actual_profile_sampling_to_mismatch_fixed Q μ I r χ J φ hb hCshift i
      (fun j hj=>(hR j hj).1) hLaw hChi (fun m hm=>(hφ m hm).1)
      (fun m hm=>(hφ m hm).2.2) hSq hON hWidth hSH hS'
    exact hh.trans (by nlinarith[mul_le_mul_of_nonneg_left hMass' (mul_nonneg hCshift hb.le)])
  have hNonneg:∀ᶠ i in atTop,0≤actualMismatchSum Q μ I r χ b η i:=
    Eventually.of_forall fun i=>sum_nonneg fun j hj=>integral_nonneg fun y=>
      mul_nonneg (sq_nonneg _) (actualRotationMismatch_nonneg μ _ _ _ _ _)
  have hConst:IsBoundedUnder (·≤·) atTop (fun _ : ℕ=>(C+Cshift*A)*b):=
    ⟨(C+Cshift*A)*b,eventually_map.2 (Eventually.of_forall fun _=>le_rfl)⟩
  have hLim:limsup (fun _ : ℕ=>(C+Cshift*A)*b) atTop≤(C+Cshift*A)*b:=by rw[limsup_const]
  have h:=limsup_exception_with_vanishing_tail (show 0<(1:ℝ) by norm_num) hNonneg
    (hPoint.mono fun i hi=>by simpa only[div_one] using hi) hConst hLim he
  exact ⟨h.1,by simpa only[div_one] using h.2⟩

end YauGap.Limit
