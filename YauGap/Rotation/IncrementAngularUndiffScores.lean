module
public import YauGap.Rotation.IncrementAngularUndiffNormalized

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory Finset
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators ENNReal NNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Sampling YauGap.Limit YauGap.Normalization YauGap.Resolvent YauGap.Spectral
namespace YauGap.Rotation
variable {n:ℕ}{M:ℕ→Set (LocalAmbient n)}{hM:∀i,Hypersurface (M i)}{P:SelectedPhysicalData M hM}{hn:2≤n}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

/-- The broad cutoff A has the same actual undifferentiated local
p budget and negligible T multiplier budget, using Aroot overlap
rather than the narrow χ overlap. -/
theorem angularIncrement_selected_undiff_scores (T:ActualSelectedSamplingFrame P hn):
    ∃ CP:ℝ,0<CP∧∀ {ι:Type*}(J:Finset ι)(Φ:ι→ℝ→ℝ),
      (∀m,Continuous (Φ m))→(∀u,∑m∈J,(Φ m u)^2≤1)→
      (∀ᶠ i in atTop,∑j∈T.F.I i,∑m∈J,(T.F.r i j*angularIncrementPScore T i j (Φ m))^2≤CP*(P.σ i)^2) ∧
      Tendsto (fun i=>(∑j∈T.F.I i,∑m∈J,(angularIncrementTensorScore T i j (Φ m))^2)/P.σ i) atTop (𝓝 0):=by
  obtain ⟨CP,hCP,hP⟩:=angularIncrement_selected_normalized_p_energy T
  refine ⟨CP,hCP,?_⟩
  intro ι J Φ hc hList
  let Q:=P.filtered (show 0<n by omega)
  let p i:=actualPoissonH1PN (Q.hM i) (incrementSelectedChargeGraph P (show 0<n by omega) i)
  let X i:=actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega) (incrementSelectedChargeGraph P (show 0<n by omega) i)
  let ξ i j m:=angularIncrementActualProfileMultiplier T.F i j (Φ m)
  have hPsq i j m:(T.F.r i j*angularIncrementPScore T i j (Φ m))^2=
      ∫q:S,((T.F.r i j)*ξ i j m q)^2*‖p i q‖^2∂ρ:=by
    unfold angularIncrementPScore
    rw [mul_pow,Real.sq_sqrt (integral_nonneg (fun _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))),←integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun q=>?_)
    change T.F.r i j^2*(ξ i j m q^2*‖p i q‖^2)=_
    ring
  have hQsq i j m:angularIncrementTensorScore T i j (Φ m)^2=∫q:S,(ξ i j m q)^2*‖X i q‖^2∂ρ:=
    Real.sq_sqrt (integral_nonneg (fun _=>mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  constructor
  · filter_upwards [eventually_ge_atTop T.G.N] with i hi
    simp_rw [hPsq]
    exact hP i hi J Φ hc hList
  · simp_rw [hQsq]
    exact angularIncrement_selected_multiplier_T_small T J Φ hc hList

/-- Literal A-only angular bootstrap, with no profile-count constant. -/
theorem angularIncrement_selected_undiff_single (T:ActualSelectedSamplingFrame P hn):
    ∃ CP:ℝ,0<CP∧
      (∀ᶠ i in atTop,∑j∈T.F.I i,(T.F.r i j*angularIncrementPScore T i j (fun _=>1))^2≤CP*(P.σ i)^2)∧
      Tendsto (fun i=>(∑j∈T.F.I i,(angularIncrementTensorScore T i j (fun _=>1))^2)/P.σ i) atTop (𝓝 0):=by
  obtain ⟨CP,hCP,h⟩:=angularIncrement_selected_undiff_scores T
  have h0:=h ({()}:Finset Unit) (fun _ _=>1) (fun _=>continuous_const) (fun _=>by norm_num)
  refine ⟨CP,hCP,?_,?_⟩
  · simpa only [sum_singleton] using h0.1
  · simpa only [sum_singleton] using h0.2

end YauGap.Rotation
