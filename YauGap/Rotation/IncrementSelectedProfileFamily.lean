module
public import YauGap.Rotation.IncrementSelectedHaarPhysical
public import YauGap.Limit.ActualPoissonH1Homogeneity

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling YauGap.Normalization YauGap.Resolvent
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators Classical
namespace YauGap.Rotation
variable {n:ℕ}{Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}{P:SelectedPhysicalData Ms hMs}{hn:2≤n}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V
local notation "G" => orthogonalStabilizer (0:V)
local notation "Tn" => CovariantTensor n
local notation "W" => Measure.real (roundVolume n) univ

def selectedProfileCharge (T:ActualSelectedSamplingFrame P hn)(i:ℕ)(j:ℤ)(Φ:ℝ→ℝ)(x:V):ℝ:=
  T.F.chi i j x*Φ ((P.filtered (show 0<n by omega)).f i x)

theorem SelectedIncrementGraph.unscaled_lip {T:ActualSelectedSamplingFrame P hn}{i:ℕ}{j:ℤ}{Φ:ℝ→ℝ}
    (A:SelectedIncrementGraph T i j Φ)(hΦ:ContDiff ℝ ∞ Φ):
    ∃ K:ℝ≥0,LipschitzOnWith K (selectedProfileCharge T i j Φ) (unitSphere n):=by
  let Q:=P.filtered (show 0<n by omega)
  obtain ⟨K,hK⟩:=actualProduct_smooth_sphere_lip ((hΦ.comp (Q.hf i)).of_le (by simp))
  exact actualProduct_mul_sphere_lip A.χLip hK

theorem SelectedIncrementGraph.tensor_eq_smul {T:ActualSelectedSamplingFrame P hn}{i:ℕ}{j:ℤ}{Φ:ℝ→ℝ}
    (A:SelectedIncrementGraph T i j Φ){K:ℝ≥0}
    (hl:LipschitzOnWith K (selectedProfileCharge T i j Φ) (unitSphere n)):
    let Q:=P.filtered (show 0<n by omega)
    actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega) A.Bg=
      Q.κ i • actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega)
        (actualLipschitzGraph (Q.hM i) (Q.hc i) (selectedProfileCharge T i j Φ) hl):=by
  dsimp only
  let Q:=P.filtered (show 0<n by omega)
  have he:EqOn (incrementSelectedProfileProduct T i j Φ) (fun x=>Q.κ i*selectedProfileCharge T i j Φ x) (Q.M i):=A.equal_trace
  have h:=actualLipschitzGraph_smul (Q.hM i) (Q.hc i) hl A.gLip (Q.κ i) he
  change A.Bg=_ at h
  rw [h,actualPoissonH1TN_smul]

/-- Profile family on the genuinely active dyadic list. The inactive
indices carry no chosen graph and are assigned zero only to give a
total sum function. -/
theorem exists_selectedIncrementGraph_family (T:ActualSelectedSamplingFrame P hn)
    {ι:Type*}(J:Finset ι)(Φ:ι→ℝ→ℝ)(L:ι→ℝ≥0)
    (hΦ:∀m∈J,ContDiff ℝ ∞ (Φ m))(hl:∀m∈J,LipschitzWith (L m) (Φ m))
    (hList:∀u,∑m∈J,(Φ m u)^2≤1):
    Nonempty (∀i j,j∈T.F.I i→∀m∈J,SelectedIncrementGraph T i j (Φ m)):=by
  refine ⟨fun i j hj m hm=>Classical.choice (exists_selectedIncrementGraph T hj (Φ m) (hΦ m hm) (hl m hm) ?_)⟩
  intro u
  have h:Φ m u^2≤1:=(single_le_sum (fun k _=>sq_nonneg (Φ k u)) hm).trans (hList u)
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

def selectedIncrementFamilyEnergy (T:ActualSelectedSamplingFrame P hn)(μ:Measure G)[IsProbabilityMeasure μ]
    {ι:Type*}(J:Finset ι)(Φ:ι→ℝ→ℝ)(b:ℝ)
    (A:∀i j,j∈T.F.I i→∀m∈J,SelectedIncrementGraph T i j (Φ m))
    (hLaw:∀i j,j∈T.F.I i→IsProbabilityMeasure (shortHaarProbability μ (b*T.F.r i j)))
    (i:ℕ)(j:ℤ)(m:ι):ℝ:=
  if hj:j∈T.F.I i then
    if hm:m∈J then
      letI:=hLaw i j hj
      let Q:=P.filtered (show 0<n by omega)
      incrementTensorEnergy (shortHaarProbability μ (b*T.F.r i j))
        (actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega) (A i j hj m hm).Bg)
    else 0
  else 0

theorem selectedIncrementFamilyEnergy_apply (T:ActualSelectedSamplingFrame P hn)(μ:Measure G)[IsProbabilityMeasure μ]
    {ι:Type*}(J:Finset ι)(Φ:ι→ℝ→ℝ)(b:ℝ)
    (A:∀i j,j∈T.F.I i→∀m∈J,SelectedIncrementGraph T i j (Φ m))
    (hLaw:∀i j,j∈T.F.I i→IsProbabilityMeasure (shortHaarProbability μ (b*T.F.r i j)))
    {i:ℕ}{j:ℤ}{m:ι}(hj:j∈T.F.I i)(hm:m∈J):
    selectedIncrementFamilyEnergy T μ J Φ b A hLaw i j m=
      letI:=hLaw i j hj
      let Q:=P.filtered (show 0<n by omega)
      incrementTensorEnergy (shortHaarProbability μ (b*T.F.r i j))
        (actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega) (A i j hj m hm).Bg):=by
  simp only [selectedIncrementFamilyEnergy,dif_pos hj,dif_pos hm]

/-- Exact match to equation (profiles), for any proof of the unscaled
charge's true Lipschitz regularity. The κ² factor occurs exactly once. -/
theorem selectedIncrementFamilyEnergy_scaled (T:ActualSelectedSamplingFrame P hn)(μ:Measure G)[IsProbabilityMeasure μ]
    {ι:Type*}(J:Finset ι)(Φ:ι→ℝ→ℝ)(b:ℝ)
    (A:∀i j,j∈T.F.I i→∀m∈J,SelectedIncrementGraph T i j (Φ m))
    (hLaw:∀i j,j∈T.F.I i→IsProbabilityMeasure (shortHaarProbability μ (b*T.F.r i j)))
    {i:ℕ}{j:ℤ}{m:ι}(hj:j∈T.F.I i)(hm:m∈J)
    {K:ℝ≥0}(hl:LipschitzOnWith K (selectedProfileCharge T i j (Φ m)) (unitSphere n)):
    letI:=hLaw i j hj
    let Q:=P.filtered (show 0<n by omega)
    W/P.σ i*selectedIncrementFamilyEnergy T μ J Φ b A hLaw i j m=
      Q.κ i^2*W/Q.σ i*incrementTensorEnergy (shortHaarProbability μ (b*T.F.r i j))
        (actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega)
          (actualLipschitzGraph (Q.hM i) (Q.hc i) (selectedProfileCharge T i j (Φ m)) hl)):=by
  dsimp only
  rw [selectedIncrementFamilyEnergy_apply T μ J Φ b A hLaw hj hm]
  dsimp only
  have he:=(A i j hj m hm).tensor_eq_smul hl
  dsimp only at he
  rw [he,incrementTensorEnergy_smul_actual]
  rw [show (P.filtered (show 0<n by omega)).σ i=P.σ i from rfl]
  ring

end YauGap.Rotation
