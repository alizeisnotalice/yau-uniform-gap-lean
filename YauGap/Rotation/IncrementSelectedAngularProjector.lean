module
public import YauGap.Rotation.IncrementSelectedAngularProjectorReceiver
public import YauGap.Rotation.IncrementAngularActualFinal
public import YauGap.Rotation.AngularGlobalProjectorSelected

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling YauGap.Normalization
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators Classical
namespace YauGap.Rotation
variable {n:ℕ}{Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}{P:SelectedPhysicalData Ms hMs}{hn:2≤n}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)

theorem increment_selected_projector_pair_of_angular (T:ActualSelectedSamplingFrame P hn)
    {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    (μ:Measure G)[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    (ν:Measure (orthogonalStabilizer (a:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]:
    ∀d:ℝ,0<d→(∀i j,j∈T.F.I i→∀q∈projectorVariable_spatialS T d i j,q∈unitSphere n→T.F.A i j q=1)→
      ProjectorVariableSpatialPair T d:=
  increment_selected_projector_pair_from_B T hw haw μ ν (angularIncrement_actual_angular_bound T hw haw μ ν)

/-- The exact family first line now consumes the actual proved
same-frame angular bound rather than requiring any pair or error
hypothesis. All constants precede b and the finite list. -/
theorem selectedSamplingFamily_first_line_actual
    {T:ActualSelectedSamplingFrame P hn}
    {μ:Measure G}[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {a:S}{ν:Measure (orthogonalStabilizer (a:V))}[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {w:V}(D:ActualSelectedSamplingKernelData T μ ν w):
    ∃ Cinc b0:ℝ,0<Cinc∧0<b0∧b0≤D.b₀∧
      ∀ {b:ℝ}(hb:0<b)(hbb:b≤b0)(hD:b≤D.b₀)(J:Finset ℝ)(Φ:ℝ→ℝ→ℝ)
        (hΦ:∀m∈J,ContDiff ℝ ∞ (Φ m)∧HasCompactSupport (Φ m)∧∀u,0≤Φ m u)
        (hList:∀u,∑m∈J,(Φ m u)^2≤1),
          ∃ e:ℕ→ℝ,(∀i,0≤e i)∧Tendsto e atTop (𝓝 0)∧∀ᶠ i in atTop,
            let F:=D.family b hb hD J Φ hΦ hList
            letI:IsProbabilityMeasure F.μ := (inferInstance : IsProbabilityMeasure μ)
            (∑j:F.Index i,F.increment i j)≤Cinc*b+e i:=
  selectedSamplingFamily_first_line_from_angular D (increment_selected_projector_pair_of_angular T D.hw D.haw μ ν)

end YauGap.Rotation
