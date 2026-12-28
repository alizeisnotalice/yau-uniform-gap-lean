module
public import YauGap.Rotation.IncrementSelectedProfileGrouped
public import YauGap.Limit.ActualSamplingFrameFamily

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling YauGap.Normalization YauGap.Resolvent
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators Classical
namespace YauGap.Rotation
variable {n:ℕ}{Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}{P:SelectedPhysicalData Ms hMs}{hn:2≤n}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "W" => Measure.real (roundVolume n) univ

/-- The exact scaled increment sum equals the original fixed-profile
sampling-family expression, with one κ_i² factor and actual Haar law. -/
theorem selectedIncrement_sampling_crosswalk {T:ActualSelectedSamplingFrame P hn}
    {μ:Measure G}[IsProbabilityMeasure μ]{a:S}{ν:Measure (orthogonalStabilizer (a:V))}{w:V}
    (D:ActualSelectedSamplingKernelData T μ ν w)
    {b:ℝ}(hb:0<b)(hbb:b≤D.b₀)(J:Finset ℝ)(Φ:ℝ→ℝ→ℝ)
    (hΦ:∀m∈J,ContDiff ℝ ∞ (Φ m)∧HasCompactSupport (Φ m)∧∀u,0≤Φ m u)
    (hList:∀u,∑m∈J,(Φ m u)^2≤1)
    (A:∀i j,j∈T.F.I i→∀m∈J,SelectedIncrementGraph T i j (Φ m))
    (hLaw:∀i j,j∈T.F.I i→IsProbabilityMeasure (shortHaarProbability μ (b*T.F.r i j)))
    (i:ℕ):
    let F:=D.family b hb hbb J Φ hΦ hList
    letI:IsProbabilityMeasure F.μ := (inferInstance : IsProbabilityMeasure μ)
    (∑j:F.Index i,F.increment i j)=∑j∈T.F.I i,∑m∈J,W/P.σ i*selectedIncrementFamilyEnergy T μ J Φ b A hLaw i j m:=by
  dsimp only
  let F:=D.family b hb hbb J Φ hΦ hList
  letI:IsProbabilityMeasure F.μ := (inferInstance : IsProbabilityMeasure μ)
  let g(j:ℤ)(m:ℝ):ℝ:=W/P.σ i*selectedIncrementFamilyEnergy T μ J Φ b A hLaw i j m
  have he(j:F.Index i):F.increment i j=g j.1 j.2:=by
    let hj:j.1.val∈T.F.I i:=j.1.property
    let hm:j.2.val∈J:=j.2.property
    have hl:LipschitzOnWith (Classical.choose (F.charge_lipschitz i j)) (selectedProfileCharge T i j.1 (Φ j.2)) (unitSphere n):=
      Classical.choose_spec (F.charge_lipschitz i j)
    have h:=selectedIncrementFamilyEnergy_scaled T μ J Φ b A hLaw hj hm hl
    dsimp only at h
    exact h.symm
  change (∑j:F.Index i,F.increment i j)=_
  simp_rw [he]
  exact F.index_sum i g

end YauGap.Rotation
