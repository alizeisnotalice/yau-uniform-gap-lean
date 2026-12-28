module
public import YauGap.Limit.ActualSamplingFrameComposition
public import YauGap.Rotation.ExponentialTangentOrbit

@[expose] public noncomputable section
open Finset MeasureTheory MeasureTheory.Measure Set Filter Function Metric TopologicalSpace
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling YauGap.Normalization
namespace YauGap.Limit
variable {n:ℕ}{M:ℕ→Set (LocalAmbient n)}{hM:∀i,Hypersurface (M i)}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G₀" => orthogonalStabilizer (0:V)

/-- Explicit genuine pole and unit tangent vector, rather than a
nontrivial rotation geometry premise. -/
theorem actualSampling_pole_tangent (n:ℕ):
    ∃a:RoundSphere n,∃w:LocalAmbient n,‖w‖=1∧⟪(a:LocalAmbient n),w⟫_ℝ=0:=by
  let i:Fin (n+2):=⟨0,by omega⟩
  let j:Fin (n+2):=⟨1,by omega⟩
  let B:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hi:‖B i‖=1:=B.orthonormal.norm_eq_one i
  have hj:‖B j‖=1:=B.orthonormal.norm_eq_one j
  have hne:i≠j:=by intro h;have hh:=congrArg Fin.val h;simp [i,j] at hh
  exact ⟨⟨B i,mem_sphere_zero_iff_norm.mpr hi⟩,B j,hj,B.orthonormal.inner_eq_zero hne⟩

/-- Actual compact group Haar, normalized on the whole stabilizer. -/
def actualSamplingHaar (y:V):Measure (orthogonalStabilizer y):=
  haarMeasure (⊤:PositiveCompacts (orthogonalStabilizer y))

instance actualSamplingHaar_haar (y:V):IsHaarMeasure (actualSamplingHaar y):=by
  unfold actualSamplingHaar
  infer_instance

instance actualSamplingHaar_probability (y:V):IsProbabilityMeasure (actualSamplingHaar y):=by
  constructor
  exact haarMeasure_self (K₀:=(⊤:PositiveCompacts (orthogonalStabilizer y)))

instance actualSamplingHaar_right (y:V):IsMulRightInvariant (actualSamplingHaar y):=
  orthogonalStabilizer_haar_rightInvariant y (actualSamplingHaar y)

set_option maxHeartbeats 2500000
/-- Actual sampling conclusion contradicts the terminal local
blow-up geometry at the same physical frame, via measurable bad sets
and the verified compactness/jump argument. -/
theorem actualSamplingFrame_false
    {P:SelectedPhysicalData M hM}{hn:2≤n}(T:ActualSelectedSamplingFrame P hn)
    {μ:Measure G₀}[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {a:S}{ν:Measure (orthogonalStabilizer (a:V))}{w:V}
    (D:ActualSelectedSamplingKernelData T μ ν w)
    (hS:ActualProfileSamplingEstimate (P.filtered (show 0<n by omega)) μ T.F.I T.F.r T.F.chi):
    False:=by
  obtain ⟨E⟩:=actual_selected_family_badSets_of_sampling hn T.G T.F
    T.a_pos T.Cpos T.Lcpos T.Kpos T.δpos T.Bnonneg T.cap_pos
    (T.cap_small.trans (by norm_num)) T.θpos T.θsmall T.θgate
    T.contactLower T.contactUpper μ (actualSamplingFrame_shift T D) hS
  exact T.false_of_bad E
end YauGap.Limit
