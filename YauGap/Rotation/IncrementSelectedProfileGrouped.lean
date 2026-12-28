module
public import YauGap.Rotation.IncrementSelectedProfileFamily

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
set_option maxHeartbeats 2400000

/-- Simultaneous literal selected-profile first line of (profiles):
genuine short-Haar increments, true physical normalizations and the
correct order of fixed profile/b and i→∞. The only remaining input is
the precise signed projector error sequence (proved separately from
the actual angular bound). -/
theorem increment_selected_profile_grouped (T:ActualSelectedSamplingFrame P hn)
    (μ:Measure G)[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {d g Mass η:ℝ}(hd:0<d)(hg:0<g)(hMass:0<Mass)(hη:0<η)(hηg:6*η≤g)(hη1:η≤1/8)
    (hGrow:∀i j,j∈T.F.I i→∀q∈projectorVariable_spatialS T d i j,q∈unitSphere n→
      ∀l,0<l→l≤g*T.F.r i j→(P.filtered (show 0<n by omega)).area i (ball q l)≤
        ENNReal.ofReal (Mass*(P.σ i/T.F.r i j)*l^n)):
    ∃ Ctest Cinc b0:ℝ,0<Ctest∧0<Cinc∧0<b0∧b0≤1∧
      (∀b,0<b→b≤b0→∀i j,j∈T.F.I i→IsProbabilityMeasure (shortHaarProbability μ (b*T.F.r i j)))∧
      ∀b,0<b→b≤b0→∀ {ι:Type*}(J:Finset ι)(Φ:ι→ℝ→ℝ)(L:ι→ℝ≥0),
        (∀m,Continuous (Φ m))→(∀m∈J,ContDiff ℝ ∞ (Φ m))→(∀m∈J,LipschitzWith (L m) (Φ m))→
        (∀u,∑m∈J,(Φ m u)^2≤1)→
        ∀ A:∀i j,j∈T.F.I i→∀m∈J,SelectedIncrementGraph T i j (Φ m),
        ∀ hLaw:∀i j,j∈T.F.I i→IsProbabilityMeasure (shortHaarProbability μ (b*T.F.r i j)),
        ∀ E:ℕ→ℤ→ι→ℝ,
          (∀ᶠ i in atTop,∀j∈T.F.I i,∀m∈J,0≤E i j m ∧
            ∀ (β:SmoothSphereTests n)(c:ℝ),IncrementComponentTest (η*T.F.r i j) Ctest β c→∀ a z:Fin (n+2),
              let Q:=P.filtered (show 0<n by omega)
              incrementErrorValue (n:=n) (Q.M i) (Q.c i) (fun x:S=>incrementSelectedErr T i j (Φ m) x) β a z≤E i j m)→
          Tendsto (fun i=>(∑j∈T.F.I i,∑m∈J,E i j m^2)/P.σ i) atTop (𝓝 0)→
          ∃ e:ℕ→ℝ,(∀i,0≤e i)∧Tendsto e atTop (𝓝 0)∧∀ᶠ i in atTop,
            (∑j∈T.F.I i,∑m∈J,W/P.σ i*selectedIncrementFamilyEnergy T μ J Φ b A hLaw i j m)≤Cinc*b+e i:=by
  obtain ⟨CT,K,b0,hCT,hK,hb0,hb1,hLaw,hEnergy⟩:=increment_selected_haar_physical T μ hd hg hMass hη hηg hη1 hGrow
  obtain ⟨CG,CJ,CP,hCG,hCJ,hCP,hScore⟩:=increment_selected_score_budget T
  have hW:0<W:=roundVolume_mass_pos n
  let Cinc:=W*(6*K^2*(CG+CJ))
  have hCinc:0<Cinc:=by dsimp only [Cinc];positivity
  refine ⟨CT,Cinc,b0,hCT,hCinc,hb0,hb1,hLaw,?_⟩
  intro b hb hbB ι J Φ L hc hs hl hList A hLaw' E hE hE0
  obtain ⟨hG,hJ,hP,hD,hQ⟩:=hScore J Φ L hc hl hList
  let Gs i j m:=incrementSelectedSourceScore T i j (Φ m)
  let Ls i j m:=incrementSelectedLeadScore T i j (Φ m)
  let Ps i j m:=incrementSelectedPScore T i j (Φ m)
  let Ds i j m:=incrementSelectedDerivScore T i j (Φ m)
  let Qs i j m:=incrementSelectedTensorScore T i j (Φ m)
  let Z:=selectedIncrementFamilyEnergy T μ J Φ b A hLaw'
  have hZ:∀ᶠ i in atTop,∀ j∈T.F.I i,∀m∈J,
      Z i j m≤(K*(b*Real.sqrt (P.σ i)*Gs i j m+Real.sqrt (P.σ i*b)*Ls i j m+
        b*T.F.r i j*Ps i j m+b*T.F.r i j*Ds i j m+Qs i j m+E i j m))^2:=by
    filter_upwards [hE] with i hi j hj m hm
    have h:=hEnergy b hb hbB hj (Φ m) (hs m hm) (A i j hj m hm) (E i j m) (hi j hj m hm).1 (hi j hj m hm).2
      (hLaw' i j hj)
    change selectedIncrementFamilyEnergy T μ J Φ b A hLaw' i j m≤_
    rw [selectedIncrementFamilyEnergy_apply T μ J Φ b A hLaw' hj hm]
    exact h
  obtain ⟨e,he,he0,hFinal⟩:=increment_selected_grouped_algebra T.F.I J P.σ P.hσ P.sigma_zero
    hb.le (hbB.trans hb1) hK.le hCG.le hCJ.le hCP.le T.F.r Gs Ls Ps Ds Qs E Z hG hJ hP hD hQ hE0 hZ
  refine ⟨fun i=>W*e i,fun i=>mul_nonneg hW.le (he i),by simpa using he0.const_mul W,?_⟩
  filter_upwards [hFinal] with i hi
  change ∑j∈T.F.I i,∑m∈J,W/P.σ i*Z i j m≤Cinc*b+W*e i
  simp_rw [←mul_sum]
  calc
    _=W*((∑j∈T.F.I i,∑m∈J,Z i j m)/P.σ i):=by ring
    _≤W*(6*K^2*(CG+CJ)*b+e i):=mul_le_mul_of_nonneg_left hi hW.le
    _=_:=by dsimp only [Cinc];ring

end YauGap.Rotation
