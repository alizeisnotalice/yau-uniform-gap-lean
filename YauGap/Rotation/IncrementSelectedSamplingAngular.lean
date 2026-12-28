module
public import YauGap.Rotation.IncrementSelectedSamplingFirstLine
public import YauGap.Rotation.ProjectorVariableChiErrorSup

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling YauGap.Normalization YauGap.Resolvent
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators Classical
namespace YauGap.Rotation
variable {n:ℕ}{Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}{P:SelectedPhysicalData Ms hMs}{hn:2≤n}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
set_option maxHeartbeats 2200000

/-- The genuine first line on the exact selected sampling family
follows from the original same-frame angular pair estimate. The
projector term is now instantiated, not postulated; its smallness
uses the true selected angular geometry and arbitrary inverse tests. -/
theorem selectedSamplingFamily_first_line_from_angular
    {T:ActualSelectedSamplingFrame P hn}{μ:Measure G}[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {a:S}{ν:Measure (orthogonalStabilizer (a:V))}{w:V}
    (D:ActualSelectedSamplingKernelData T μ ν w)
    (hAngular:∀d:ℝ,0<d → (∀i j,j∈T.F.I i→∀q∈projectorVariable_spatialS T d i j,q∈unitSphere n→T.F.A i j q=1)→
      ProjectorVariableSpatialPair T d):
    ∃ Cinc b0:ℝ,0<Cinc∧0<b0∧b0≤D.b₀∧
      ∀ {b:ℝ}(hb:0<b)(hbb:b≤b0)(hD:b≤D.b₀)(J:Finset ℝ)(Φ:ℝ→ℝ→ℝ)
        (hΦ:∀m∈J,ContDiff ℝ ∞ (Φ m)∧HasCompactSupport (Φ m)∧∀u,0≤Φ m u)
        (hList:∀u,∑m∈J,(Φ m u)^2≤1),
          ∃ e:ℕ→ℝ,(∀i,0≤e i)∧Tendsto e atTop (𝓝 0)∧∀ᶠ i in atTop,
            let F:=D.family b hb hD J Φ hΦ hList
            letI:IsProbabilityMeasure F.μ := (inferInstance : IsProbabilityMeasure μ)
            (∑j:F.Index i,F.increment i j)≤Cinc*b+e i:=by
  obtain ⟨d,g,Mass,B,H,hd,hd1,hg,hMass,hB,hH,hA,hGrow,hRest⟩:=projectorVariable_actual_spatial_local T
  let η:=min (g/6) (1/8:ℝ)
  have hη:0<η:=lt_min (by positivity) (by norm_num)
  have hηg:6*η≤g:=by
    have h:η≤g/6:=min_le_left _ _
    linarith only [h]
  have hη1:η≤1/8:=min_le_right _ _
  obtain ⟨Ctest,Cinc,b0,hCT,hCI,hb0,hbb,hLine⟩:=selectedSamplingFamily_first_line D hd hg hMass hη hηg hη1 hGrow
  refine ⟨Cinc,b0,hCI,hb0,hbb,?_⟩
  intro b hb hb0 hD J Φ hΦ hList
  have hl(m:ℝ):∃ L:ℝ≥0,m∈J→LipschitzWith L (Φ m):=by
    by_cases hm:m∈J
    · obtain ⟨L,hL⟩:=ContDiff.lipschitzWith_of_hasCompactSupport (hΦ m hm).2.1 (hΦ m hm).1 (by simp)
      exact ⟨L,fun _=>hL⟩
    · exact ⟨0,fun h=>False.elim (hm h)⟩
  choose L hL using hl
  obtain ⟨A⟩:=exists_selectedIncrementGraph_family T J Φ L (fun m hm=>(hΦ m hm).1) hL hList
  obtain ⟨E,hE,hE0⟩:=selected_projectorChi_error_sup_list T hd hMass hη hηg hη1 hCT.le hGrow J Φ
    (fun m hm=>(hΦ m hm).1) (fun m hm=>(hΦ m hm).2.1) A hAngular
  exact hLine hb hb0 hD J Φ hΦ hList E (Eventually.of_forall hE) hE0

end YauGap.Rotation
