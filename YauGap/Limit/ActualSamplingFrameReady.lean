module
public import YauGap.Limit.ActualSamplingFrameAngularActual

@[expose] public noncomputable section
open Finset MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling YauGap.Normalization
namespace YauGap.Limit
variable {n:ℕ}{M:ℕ→Set (LocalAmbient n)}{hM:∀i,Hypersurface (M i)}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G₀" => orthogonalStabilizer (0:V)

/-- The sampling receiver with both true angular inputs discharged.
Only the literal finite-list Hodge α bounds remain as a separate
analytic prerequisite. -/
theorem actualSamplingFrame_sampling_of_alpha
    {P:SelectedPhysicalData M hM}{hn:2≤n}(T:ActualSelectedSamplingFrame P hn)
    (μ:Measure G₀)[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {a:S}(ν:Measure (orthogonalStabilizer (a:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {w:V}(D:ActualSelectedSamplingKernelData T μ ν w)
    (hAlpha:ActualSamplingFrameAlpha D):
    ActualProfileSamplingEstimate (P.filtered (show 0<n by omega)) μ T.F.I T.F.r T.F.chi:=
  actualSamplingFrame_compose T μ ν D (actualSamplingFrame_angular T μ ν D)
    (actualSamplingFrame_increment D) hAlpha

/-- Same frame, actual compact group rotation probability, all
remaining geometric contradiction machinery is already proved. -/
theorem actualSamplingFrame_false_of_alpha
    {P:SelectedPhysicalData M hM}{hn:2≤n}(T:ActualSelectedSamplingFrame P hn)
    (μ:Measure G₀)[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {a:S}(ν:Measure (orthogonalStabilizer (a:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {w:V}(D:ActualSelectedSamplingKernelData T μ ν w)
    (hAlpha:ActualSamplingFrameAlpha D):False:=
  actualSamplingFrame_false T D (actualSamplingFrame_sampling_of_alpha T μ ν D hAlpha)
end YauGap.Limit
