module
public import YauGap.Rotation.IncrementSelectedSamplingCrosswalk

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling YauGap.Normalization YauGap.Resolvent
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators Classical
namespace YauGap.Rotation
variable {n:ℕ}{Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}{P:SelectedPhysicalData Ms hMs}{hn:2≤n}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
set_option maxHeartbeats 2400000

/-- Equality of the true fixed-family increment when the functions
coincide on the finite active profile list. Values outside that list
are not part of the statement and can be filled by zero. -/
theorem selectedSamplingFamily_increment_list_congr {T:ActualSelectedSamplingFrame P hn}
    {μ:Measure G}[IsProbabilityMeasure μ]{a:S}{ν:Measure (orthogonalStabilizer (a:V))}{w:V}
    (D:ActualSelectedSamplingKernelData T μ ν w)
    {b:ℝ}(hb:0<b)(hbb:b≤D.b₀)(J:Finset ℝ)(Φ Ψ:ℝ→ℝ→ℝ)
    (hΦ:∀m∈J,ContDiff ℝ ∞ (Φ m)∧HasCompactSupport (Φ m)∧∀u,0≤Φ m u)
    (hΨ:∀m∈J,ContDiff ℝ ∞ (Ψ m)∧HasCompactSupport (Ψ m)∧∀u,0≤Ψ m u)
    (hList:∀u,∑m∈J,(Φ m u)^2≤1)(hList':∀u,∑m∈J,(Ψ m u)^2≤1)
    (he:∀m∈J,Φ m=Ψ m)(i:ℕ):
    let F:=D.family b hb hbb J Φ hΦ hList
    let H:=D.family b hb hbb J Ψ hΨ hList'
    letI:IsProbabilityMeasure F.μ := (inferInstance : IsProbabilityMeasure μ)
    letI:IsProbabilityMeasure H.μ := (inferInstance : IsProbabilityMeasure μ)
    (∑j:F.Index i,F.increment i j)=∑j:H.Index i,H.increment i j:=by
  dsimp only
  let F:=D.family b hb hbb J Φ hΦ hList
  let H:=D.family b hb hbb J Ψ hΨ hList'
  letI:IsProbabilityMeasure F.μ := (inferInstance : IsProbabilityMeasure μ)
  letI:IsProbabilityMeasure H.μ := (inferInstance : IsProbabilityMeasure μ)
  change (∑j:F.Index i,F.increment i j)=∑j:F.Index i,H.increment i j
  apply sum_congr rfl
  intro j _
  have hCharge:EqOn (F.charge i j) (H.charge i j) (F.Q.M i):=by
    intro x _
    change T.F.chi i j.1 x*Φ j.2 (F.Q.f i x)=T.F.chi i j.1 x*Ψ j.2 (H.Q.f i x)
    rw [he j.2 j.2.property]
    rfl
  have ht:F.tensor i j=H.tensor i j:=by
    unfold ActualSamplingFixedFamily.tensor
    rw [actualLipschitzGraph_eqOn (F.Q.hM i) (F.Q.hc i) (Classical.choose_spec (F.charge_lipschitz i j))
      (Classical.choose_spec (H.charge_lipschitz i j)) hCharge]
    rfl
  unfold ActualSamplingFixedFamily.increment
  rw [ht]
  rfl

/-- Actual physical first-line receiver in the exact Limit sampling
notation, with the finite profile list requiring smooth compact
support only at indices in the list. Constants precede b and Φ.
The remaining signed projector error is the independently verified
selected frame result, not a sampling assumption. -/
theorem selectedSamplingFamily_first_line {T:ActualSelectedSamplingFrame P hn}
    {μ:Measure G}[IsHaarMeasure μ][IsProbabilityMeasure μ]{a:S}{ν:Measure (orthogonalStabilizer (a:V))}{w:V}
    (D:ActualSelectedSamplingKernelData T μ ν w)
    {d g Mass η:ℝ}(hd:0<d)(hg:0<g)(hMass:0<Mass)(hη:0<η)(hηg:6*η≤g)(hη1:η≤1/8)
    (hGrow:∀i j,j∈T.F.I i→∀q∈projectorVariable_spatialS T d i j,q∈unitSphere n→
      ∀l,0<l→l≤g*T.F.r i j→(P.filtered (show 0<n by omega)).area i (ball q l)≤
        ENNReal.ofReal (Mass*(P.σ i/T.F.r i j)*l^n)):
    ∃ Ctest Cinc b0:ℝ,0<Ctest∧0<Cinc∧0<b0∧b0≤D.b₀∧
      ∀ {b:ℝ}(hb:0<b)(hbb:b≤b0)(hD:b≤D.b₀)(J:Finset ℝ)(Φ:ℝ→ℝ→ℝ)
        (hΦ:∀m∈J,ContDiff ℝ ∞ (Φ m)∧HasCompactSupport (Φ m)∧∀u,0≤Φ m u)
        (hList:∀u,∑m∈J,(Φ m u)^2≤1)
        (E:ℕ→ℤ→ℝ→ℝ),
          (∀ᶠ i in atTop,∀j∈T.F.I i,∀m∈J,0≤E i j m ∧
            ∀ (β:SmoothSphereTests n)(c:ℝ),IncrementComponentTest (η*T.F.r i j) Ctest β c→∀ a z:Fin (n+2),
              let Q:=P.filtered (show 0<n by omega)
              incrementErrorValue (n:=n) (Q.M i) (Q.c i) (fun x:S=>incrementSelectedErr T i j (Φ m) x) β a z≤E i j m)→
          Tendsto (fun i=>(∑j∈T.F.I i,∑m∈J,E i j m^2)/P.σ i) atTop (𝓝 0)→
          ∃ e:ℕ→ℝ,(∀i,0≤e i)∧Tendsto e atTop (𝓝 0)∧∀ᶠ i in atTop,
            let F:=D.family b hb hD J Φ hΦ hList
            letI:IsProbabilityMeasure F.μ := (inferInstance : IsProbabilityMeasure μ)
            (∑j:F.Index i,F.increment i j)≤Cinc*b+e i:=by
  obtain ⟨CT,CI,b0,hCT,hCI,hb0,hb1,hLaw,hEst⟩:=increment_selected_profile_grouped T μ hd hg hMass hη hηg hη1 hGrow
  refine ⟨CT,CI,min b0 D.b₀,hCT,hCI,lt_min hb0 D.bpos,min_le_right _ _,?_⟩
  intro b hb hbb hD J Φ hΦ hList E hE hE0
  have hB:b≤b0:=hbb.trans (min_le_left _ _)
  let Ψ:ℝ→ℝ→ℝ:=fun m=>if m∈J then Φ m else fun _=>0
  have he(m:ℝ)(hm:m∈J):Ψ m=Φ m:=if_pos hm
  have hs(m:ℝ)(hm:m∈J):ContDiff ℝ ∞ (Ψ m)∧HasCompactSupport (Ψ m)∧∀u,0≤Ψ m u:=by rw [he m hm];exact hΦ m hm
  have hc(m:ℝ):Continuous (Ψ m):=by
    by_cases hm:m∈J
    · exact (hs m hm).1.continuous
    · simp only [Ψ,if_neg hm];exact continuous_const
  have hS(u:ℝ):∑m∈J,(Ψ m u)^2≤1:=(sum_congr rfl (fun m hm=>by rw [he m hm])).trans_le (hList u)
  have hL(m:ℝ):∃ L:ℝ≥0,m∈J→LipschitzWith L (Ψ m):=by
    by_cases hm:m∈J
    · obtain ⟨L,hL⟩:=ContDiff.lipschitzWith_of_hasCompactSupport (hs m hm).2.1 (hs m hm).1 (by simp)
      exact ⟨L,fun _=>hL⟩
    · exact ⟨0,fun h=>False.elim (hm h)⟩
  choose L hLip using hL
  obtain ⟨A⟩:=exists_selectedIncrementGraph_family T J Ψ L (fun m hm=>(hs m hm).1) hLip hS
  have hE':∀ᶠ i in atTop,∀ j∈T.F.I i,∀ m∈J,0≤E i j m ∧
      ∀ (β:SmoothSphereTests n)(c:ℝ),IncrementComponentTest (η*T.F.r i j) CT β c→∀ a z:Fin (n+2),
        let Q:=P.filtered (show 0<n by omega)
        incrementErrorValue (n:=n) (Q.M i) (Q.c i) (fun x:S=>incrementSelectedErr T i j (Ψ m) x) β a z≤E i j m:=by
    filter_upwards [hE] with i hi j hj m hm
    rw [he m hm]
    exact hi j hj m hm
  let Hlaw:=hLaw b hb hB
  obtain ⟨e,he0,heT,hBound⟩:=hEst b hb hB J Ψ L hc (fun m hm=>(hs m hm).1) hLip hS A Hlaw E hE' hE0
  refine ⟨e,he0,heT,?_⟩
  filter_upwards [hBound] with i hi
  have hh:=selectedIncrement_sampling_crosswalk D hb hD J Ψ hs hS A Hlaw i
  have hcong:=selectedSamplingFamily_increment_list_congr D hb hD J Φ Ψ hΦ hs hList hS (fun m hm=>(he m hm).symm) i
  dsimp only at hh hcong
  exact hcong.trans_le (hh.trans_le hi)

end YauGap.Rotation
