module
public import YauGap.Rotation.IncrementAngularHaarPhysical
public import YauGap.Limit.ActualPoissonH1Homogeneity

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

theorem AngularIncrementGraph.tensor_A_smul {T:ActualSelectedSamplingFrame P hn}{i:ℕ}{j:ℤ}
    (A:AngularIncrementGraph T i j (fun _=>1)){K:ℝ≥0}
    (hl:LipschitzOnWith K (T.F.A i j) (unitSphere n)):
    let Q:=P.filtered (show 0<n by omega)
    actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega) A.Bg=
      Q.κ i • actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega)
        (actualLipschitzGraph (Q.hM i) (Q.hc i) (T.F.A i j) hl):=by
  dsimp only
  let Q:=P.filtered (show 0<n by omega)
  have he:EqOn (angularIncrementProfileProduct T i j (fun _=>1)) (fun x=>Q.κ i*T.F.A i j x) (Q.M i):=by
    intro q hq
    have h:=A.equal_trace hq
    unfold angularIncrementGValue at h
    simpa only [mul_one] using h
  have h:=actualLipschitzGraph_smul (Q.hM i) (Q.hc i) hl A.gLip (Q.κ i) he
  change A.Bg=_ at h
  rw[h,actualPoissonH1TN_smul]

theorem angularIncrement_A_lip (T:ActualSelectedSamplingFrame P hn):
    ∃ L:ℝ,0<L∧∀i j,j∈T.F.I i→
      LipschitzOnWith ((L/T.F.r i j).toNNReal) (T.F.A i j) (unitSphere n):=by
  obtain ⟨L,hL,h⟩:=angularA_spatial_multiplier_lip T (fun _=>1) (B:=1) (by norm_num)
    (fun _=>by norm_num) (show LipschitzWith 0 (fun _:ℝ=>(1:ℝ)) from LipschitzWith.const _)
  refine ⟨L,hL,?_⟩
  intro i j hj
  simpa only [mul_one] using (h i j hj).1

theorem angularActual_source_scores (T:ActualSelectedSamplingFrame P hn):
    ∃ C:ℝ,0<C∧∀ᶠ i in atTop,
      (∑j∈T.F.I i,(angularIncrementSourceScore T i j (fun _=>1))^2)≤C∧
      (∑j∈T.F.I i,(angularIncrementLeadScore T i j (fun _=>1))^2)≤C:=by
  obtain ⟨C,hC,h⟩:=angularActual_energy T
  refine ⟨C,hC,?_⟩
  filter_upwards[h] with i hi
  let Q:=P.filtered (show 0<n by omega)
  have hu (j:ℤ):(angularIncrementSourceScore T i j (fun _=>1))^2=
      ∫q,‖T.F.A i j q‖^2∂Q.area i:=by
    unfold angularIncrementSourceScore
    rw[Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _)]
    simp only [mul_one,Real.norm_eq_abs,sq_abs];rfl
  have hv (j:ℤ):(angularIncrementLeadScore T i j (fun _=>1))^2=
      ∫q,‖intrinsicTraceGradient (Q.M i) (T.F.A i j) q‖^2∂Q.area i:=by
    unfold angularIncrementLeadScore
    rw[Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _)]
    simp only [one_smul];rfl
  simp_rw[hu,hv]
  have hSum:=hi.2
  rw[Finset.sum_add_distrib] at hSum
  have hpos₁:0≤∑j∈T.F.I i,∫x,‖T.F.A i j x‖^2∂Q.area i:=sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _
  have hpos₂:0≤∑j∈T.F.I i,∫x,‖intrinsicTraceGradient (Q.M i) (T.F.A i j) x‖^2∂Q.area i:=sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _
  have hpos₃:0≤∑j∈T.F.I i,∫x,(angularActualErr T i j x)^2∂Q.area i:=sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _
  constructor <;> linarith
end YauGap.Rotation
