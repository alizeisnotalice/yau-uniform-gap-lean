module
public import YauGap.Limit.ActualSamplingFrameContradiction
public import YauGap.Rotation.IncrementAngularActualFinal
public import YauGap.Rotation.IncrementSelectedAngularProjector

@[expose] public noncomputable section
open Finset MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling YauGap.Normalization
namespace YauGap.Limit
variable {n:ℕ}{M:ℕ→Set (LocalAmbient n)}{hM:∀i,Hypersurface (M i)}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G₀" => orthogonalStabilizer (0:V)

/-- The actual angular B supersum, now supplied by the full
same-frame angular theorem, with no assumed increment/error. -/
theorem actualSamplingFrame_angular
    {P:SelectedPhysicalData M hM}{hn:2≤n}(T:ActualSelectedSamplingFrame P hn)
    (μ:Measure G₀)[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {a:S}(ν:Measure (orthogonalStabilizer (a:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {w:V}(D:ActualSelectedSamplingKernelData T μ ν w):
    ActualSamplingFrameAngular T μ ν w:=by
  obtain ⟨δ,CA,g,K,hδ,hCA,hg,hK,hGrow,hB⟩:=angularIncrement_actual_angular_bound T D.hw D.haw μ ν
  refine ⟨CA,δ/2,hCA.le,half_pos hδ,?_⟩
  intro b hb hbb
  exact hB hb (hbb.trans_lt (half_lt_self hδ))

/-- The actual first-line estimate from the same angular theorem and
the true selected compensation error; no limit hypothesis. -/
theorem actualSamplingFrame_increment
    {P:SelectedPhysicalData M hM}{hn:2≤n}{T:ActualSelectedSamplingFrame P hn}
    {μ:Measure G₀}[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {a:S}{ν:Measure (orthogonalStabilizer (a:V))}[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {w:V}(D:ActualSelectedSamplingKernelData T μ ν w):
    ActualSamplingFrameIncrement D:=by
  obtain ⟨Cinc,b₀,hCinc,hb₀,hD,hH⟩:=selectedSamplingFamily_first_line_actual D
  refine ⟨Cinc,b₀,hCinc.le,hb₀,hD,?_⟩
  intro b hb hbb hb0 J φ hφ hSq
  obtain ⟨e,he0,he,h⟩:=hH hb hb0 hbb J φ hφ hSq
  exact ⟨e,he,h⟩
end YauGap.Limit
