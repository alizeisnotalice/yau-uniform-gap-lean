module
public import YauGap.Rotation.IncrementSelectedHaarPhysical
public import YauGap.Rotation.IncrementAngularFixedPhysical
public import YauGap.Rotation.IncrementErrorSup

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling YauGap.Normalization YauGap.Resolvent
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
namespace YauGap.Rotation
variable {n:ℕ}{Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}{P:SelectedPhysicalData Ms hMs}{hn:2≤n}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V
local notation "G" => orthogonalStabilizer (0:V)
local notation "Tn" => CovariantTensor n

/-- Actual selected source fixed-rotation bound lifted to genuine
short-Haar squared energy, uniformly for all true dyadic radii. The
signed error is measured against the actual larger inverse-test
supremum at scale ηr, rather than a chosen rotation. -/
theorem angularIncrement_haar_physical (T:ActualSelectedSamplingFrame P hn)
    (μ:Measure G)[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {d g Mass η:ℝ}(hd:0<d)(hg:0<g)(hMass:0<Mass)(hη:0<η)(hηg:6*η≤g)(hη1:η≤1/8)
    (hGrow:∀i j,j∈T.F.I i→∀q∈angularActualSupport T i j,
      ∀l,0<l→l≤g*T.F.r i j→(P.filtered (show 0<n by omega)).area i (ball q l)≤
        ENNReal.ofReal (Mass*(P.σ i/T.F.r i j)*l^n)):
    ∃ C K b0:ℝ,0<C∧0<K∧0<b0∧b0≤1∧
      (∀b,0<b→b≤b0→∀i j,j∈T.F.I i→IsProbabilityMeasure (shortHaarProbability μ (b*T.F.r i j)))∧
      ∀b,0<b→b≤b0→∀ {i:ℕ}{j:ℤ}(hj:j∈T.F.I i)
        (Φ:ℝ→ℝ)(hΦ:ContDiff ℝ ∞ Φ)(A:AngularIncrementGraph T i j Φ)
        (E:ℝ),0≤E→
        (∀ (β:SmoothSphereTests n)(c:ℝ),IncrementComponentTest (b*T.F.r i j) C β c→∀ a z:Fin (n+2),
          let Q:=P.filtered (show 0<n by omega)
          incrementErrorValue (n:=n) (Q.M i) (Q.c i) (fun x:S=>angularIncrementSelectedErr T i j Φ x) β a z≤E)→
        ∀ hLaw:IsProbabilityMeasure (shortHaarProbability μ (b*T.F.r i j)),
          letI:=hLaw
          let Q:=P.filtered (show 0<n by omega)
          let Tg:=actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega) A.Bg
          incrementTensorEnergy (shortHaarProbability μ (b*T.F.r i j)) Tg≤
          (K*(b*Real.sqrt (P.σ i)*angularIncrementSourceScore T i j Φ+
             Real.sqrt (P.σ i*b)*angularIncrementLeadScore T i j Φ+
             b*T.F.r i j*angularIncrementPScore T i j Φ+
             b*T.F.r i j*angularIncrementDerivScore T i j Φ+angularIncrementTensorScore T i j Φ+E))^2:=by
  obtain ⟨C,K,hC,hK,hFix⟩:=angularIncrement_fixed_physical T hd hg hMass hη hηg hGrow
  obtain ⟨δ,hδ,hHair⟩:=incrementTensorEnergy_short_bound n
  obtain ⟨δM,c,Km,hδM,hc,hKm,hME⟩:=shortRotationBall_haar_mass n (EuclideanSpace.basisFun (Fin (n+2)) ℝ) (μ:=μ)
  let b0:=min η (min (δ/2) (min (δM/2) 1))
  have hb0:0<b0:=lt_min hη (lt_min (by positivity) (lt_min (by positivity) (by norm_num)))
  have hbη:b0≤η:=min_le_left _ _
  have hbδ:b0≤δ/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hbM:b0≤δM/2:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hb1:b0≤1:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hBall b (hb:0<b)(hB:b≤b0) i j (hj:j∈T.F.I i):
      MeasurableSet (shortRotationBall V (b*T.F.r i j))∧μ (shortRotationBall V (b*T.F.r i j))≠0:=by
    have ht:=mul_pos hb (T.F.scale i j hj).1
    have htm:b*T.F.r i j<δM:=((mul_le_of_le_one_right hb.le (T.F.scale i j hj).2).trans (hB.trans hbM)).trans_lt (by linarith)
    obtain ⟨he,hMass,_⟩:=hME _ ht htm
    exact ⟨he,fun hz=>by rw [hz,ENNReal.toReal_zero] at hMass;exact (not_le_of_gt (mul_pos hc (pow_pos ht _))) hMass⟩
  refine ⟨C,K,b0,hC,hK,hb0,hb1,fun b hb hB i j hj=>shortHaarProbability_isProbability μ
    (hBall b hb hB i j hj).1 (hBall b hb hB i j hj).2,?_⟩
  intro b hb hB i j hj Φ hΦ A E hE hErr hLaw
  letI:=hLaw
  let r:=T.F.r i j
  let Q:=P.filtered (show 0<n by omega)
  let Tg:=actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega) A.Bg
  have hr:0<r:=(T.F.scale i j hj).1
  have hr1:r≤1:=(T.F.scale i j hj).2
  have ht:0<b*r:=mul_pos hb hr
  have htr:b*r≤η*r:=mul_le_mul_of_nonneg_right (hB.trans hbη) hr.le
  have hrs:η*r≤1/8:=(mul_le_of_le_one_right hη.le hr1).trans hη1
  have htd:b*r<δ:=((mul_le_of_le_one_right hb.le hr1).trans (hB.trans hbδ)).trans_lt (by linarith)
  let Vb:=K*(b*Real.sqrt (P.σ i)*angularIncrementSourceScore T i j Φ+Real.sqrt (P.σ i*b)*angularIncrementLeadScore T i j Φ+
    b*r*angularIncrementPScore T i j Φ+b*r*angularIncrementDerivScore T i j Φ+angularIncrementTensorScore T i j Φ+E)
  have hG:0≤angularIncrementSourceScore T i j Φ:=Real.sqrt_nonneg _
  have hL:0≤angularIncrementLeadScore T i j Φ:=Real.sqrt_nonneg _
  have hP:0≤angularIncrementPScore T i j Φ:=Real.sqrt_nonneg _
  have hD:0≤angularIncrementDerivScore T i j Φ:=Real.sqrt_nonneg _
  have hQ:0≤angularIncrementTensorScore T i j Φ:=Real.sqrt_nonneg _
  have hVb:0≤Vb:=by dsimp only [Vb];positivity
  have hNorm (u:stabilizerCoordinates (EuclideanSpace.basisFun (Fin (n+2)) ℝ) (0:V)) (hu:‖u‖≤b*r):
      ‖Tg-incrementTensorFixedLp (stabilizerExp (EuclideanSpace.basisFun (Fin (n+2)) ℝ) 0 u) Tg‖≤Vb:=by
    have hf:=hFix hj Φ hΦ A ht htr hrs E hE
      (fun β c hβ a z=>hErr β c hβ a z) _ u hu
    refine hf.trans_eq ?_
    dsimp only [Vb]
    rw [mul_div_cancel_right₀ b hr.ne']
    have h:Q.σ i*(b*r)/r=P.σ i*b:=by
      change P.σ i*(b*r)/r=P.σ i*b
      field_simp [hr.ne']
    rw [h]
    rfl
  exact hHair ht htd (hBall b hb hB i j hj).1 (hBall b hb hB i j hj).2 Tg Vb hVb hNorm

end YauGap.Rotation
