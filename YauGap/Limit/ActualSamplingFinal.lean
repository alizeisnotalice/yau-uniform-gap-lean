module
public import YauGap.Limit.ActualSamplingFrameReady
public import YauGap.Hodge.ActualProductTestWedgeFrameActual

@[expose] public noncomputable section
open Finset MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling YauGap.Normalization
namespace YauGap.Limit
variable {n:ℕ}{M:ℕ→Set (LocalAmbient n)}{hM:∀i,Hypersurface (M i)}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G₀" => orthogonalStabilizer (0:V)

/-- All original §§4–6 sampling on the same actual selected geometry. -/
theorem actualSamplingFrame_sampling_actual
    {P:SelectedPhysicalData M hM}{hn:2≤n}(T:ActualSelectedSamplingFrame P hn)
    (μ:Measure G₀)[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {a:S}(ν:Measure (orthogonalStabilizer (a:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {w:V}(D:ActualSelectedSamplingKernelData T μ ν w):
    ActualProfileSamplingEstimate (P.filtered (show 0<n by omega)) μ T.F.I T.F.r T.F.chi:=
  actualSamplingFrame_sampling_of_alpha T μ ν D (actualProduct_frame_alpha T μ ν D)

/-- The actual selected configuration from a hypothetical threshold
sequence cannot exist. Every object, normalization, radius and
rotation is the genuine construction from that same P. -/
theorem no_selected_physical_data (P:SelectedPhysicalData M hM) (hn:2≤n):False:=by
  obtain ⟨T⟩:=exists_actual_selected_sampling_frame P hn
  obtain ⟨a,w,hw,haw⟩:=actualSampling_pole_tangent n
  let μ:=actualSamplingHaar (0:V)
  let ν:=actualSamplingHaar (a:V)
  letI:IsHaarMeasure μ:=actualSamplingHaar_haar _
  letI:IsProbabilityMeasure μ:=actualSamplingHaar_probability _
  letI:IsMulRightInvariant μ:=actualSamplingHaar_right _
  letI:IsHaarMeasure ν:=actualSamplingHaar_haar _
  letI:IsProbabilityMeasure ν:=actualSamplingHaar_probability _
  obtain ⟨D⟩:=exists_actualSelectedSamplingKernelData T μ ν hw haw
  exact actualSamplingFrame_false T D (actualSamplingFrame_sampling_actual T μ ν D)
end YauGap.Limit
