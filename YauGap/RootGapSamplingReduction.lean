module
public import YauGap.RootGapReduction
public import YauGap.Limit.ActualSelectedSamplingFrame
public import YauGap.Limit.ActualRotationSpatialSamplingReceiver
public import YauGap.Sampling.ActualSpatialCutoffShift
public import YauGap.Rotation.ExponentialUniformKernel

@[expose] public noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Topology NNReal
namespace YauGap
open Normalization Limit Sampling Rotation

/-- Compact-group normalized Haar is right-invariant by uniqueness,
with no dependence on any additional choices of area or rotation. -/
theorem root_compactHaar_right {F:Type*}[NormedAddCommGroup F][InnerProductSpace ℝ F]
    [CompleteSpace F][FiniteDimensional ℝ F] :
    IsMulRightInvariant (compactHaarProbability (orthogonalStabilizer (0:F))) := by
  let G:=orthogonalStabilizer (0:F)
  let μ:=compactHaarProbability G
  constructor
  intro g
  let U : TopologicalSpace.PositiveCompacts G := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let μ' := Measure.map (· * g) μ
  have : IsProbabilityMeasure μ' :=
    (Measure.isProbabilityMeasure_map_iff (measurable_id.mul_const g).aemeasurable).mpr inferInstance
  have hμ' : haarMeasure U = μ' := (haarMeasure_eq_iff U μ').mpr measure_univ
  have hμ : haarMeasure U = μ := (haarMeasure_eq_iff U μ).mpr measure_univ
  exact hμ'.symm.trans hμ

/-- Exact final reduction once the one remaining literal profile sampling
estimate has been established, using the same selected geometric frame,
actual Haar measure and true spatial cutoffs. No new surfaces/scales. -/
theorem root_gap_of_selected_sampling {n:ℕ}(hn:2≤n)
    (hSampling:∀{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}
      (P:SelectedPhysicalData M hM)(T:ActualSelectedSamplingFrame P hn),
      ActualProfileSamplingEstimate (P.filtered (show 0<n by omega))
        (compactHaarProbability (orthogonalStabilizer (0:E (n+2)))) T.F.I T.F.r T.F.chi):Gap n:=by
  apply gap_of_no_selectedPhysical hn
  intro M hM P
  obtain ⟨T⟩:=exists_actual_selected_sampling_frame P hn
  let μ:=compactHaarProbability (orthogonalStabilizer (0:E (n+2)))
  letI:IsMulRightInvariant μ:=root_compactHaar_right
  have hShift:=actualSpatial_family_shift hn T.G T.F T.a_pos T.Cpos T.Lcpos T.Kpos T.δpos T.εpos
    T.cap_pos (T.cap_small.trans (by norm_num)) T.contactLower T.contactUpper
  obtain ⟨Bad⟩:=actual_selected_family_badSets_of_sampling hn T.G T.F T.a_pos T.Cpos T.Lcpos T.Kpos T.δpos T.Bnonneg
    T.cap_pos (T.cap_small.trans (by norm_num)) T.θpos T.θsmall T.θgate T.contactLower T.contactUpper μ hShift (hSampling P T)
  exact T.false_of_bad Bad

end YauGap
