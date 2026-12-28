module
public import YauGap.Rotation.IncrementSelectedGroupedAlgebra
public import YauGap.Rotation.IncrementSelectedRemainderLists
public import YauGap.Rotation.IncrementSelectedPhysicalNormalizedBudget

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory MeasureTheory.Measure Finset
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators ENNReal NNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Sampling YauGap.Limit YauGap.Normalization YauGap.Resolvent
namespace YauGap.Rotation
variable {n:ℕ}{Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}{P:SelectedPhysicalData Ms hMs}{hn:2≤n}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

theorem increment_selected_scores_nonneg (T:ActualSelectedSamplingFrame P hn) (i:ℕ)(j:ℤ)(Φ:ℝ→ℝ):
    0≤ incrementSelectedSourceScore T i j Φ ∧ 0≤ incrementSelectedLeadScore T i j Φ ∧
    0≤ incrementSelectedPScore T i j Φ ∧0≤ incrementSelectedDerivScore T i j Φ∧0≤ incrementSelectedTensorScore T i j Φ:=
  ⟨Real.sqrt_nonneg _,Real.sqrt_nonneg _,Real.sqrt_nonneg _,Real.sqrt_nonneg _,Real.sqrt_nonneg _⟩

/-- The five actual physical/normalized squared scores satisfy the
simultaneous selected-frame bounds, with constants before the profile
list. No canonical tensors or derivatives are independent variables. -/
theorem increment_selected_score_budget (T:ActualSelectedSamplingFrame P hn):
    ∃ CG CJ CP:ℝ,0<CG∧0<CJ∧0<CP∧∀ {ι:Type*}(J:Finset ι)(Φ:ι→ℝ→ℝ)(L:ι→ℝ≥0),
      (∀m,Continuous (Φ m))→(∀m∈J,LipschitzWith (L m) (Φ m))→(∀u,∑m∈J,(Φ m u)^2≤1)→
      (∀ᶠ i in atTop,∑j∈T.F.I i,∑m∈J,(incrementSelectedSourceScore T i j (Φ m))^2≤CG) ∧
      (∀ᶠ i in atTop,∑j∈T.F.I i,∑m∈J,(incrementSelectedLeadScore T i j (Φ m))^2≤CJ) ∧
      (∀ᶠ i in atTop,∑j∈T.F.I i,∑m∈J,(T.F.r i j*incrementSelectedPScore T i j (Φ m))^2≤CP*(P.σ i)^2) ∧
      Tendsto (fun i=>(∑j∈T.F.I i,∑m∈J,(T.F.r i j*incrementSelectedDerivScore T i j (Φ m))^2)/P.σ i) atTop (𝓝 0) ∧
      Tendsto (fun i=>(∑j∈T.F.I i,∑m∈J,(incrementSelectedTensorScore T i j (Φ m))^2)/P.σ i) atTop (𝓝 0):=by
  obtain ⟨CG,CJ,hCG,hCJ,hGL⟩:=increment_actual_selected_profile_budget (projectorVariable_frameContact T) hn
    T.a_pos T.Kpos T.δpos T.cap_pos T.εpos T.Lcpos (le_trans (by norm_num) T.Λone) T.Bnonneg
  obtain ⟨CP,hCP,hP⟩:=increment_selected_normalized_p_energy T
  refine ⟨CG,CJ,CP,hCG,hCJ,hCP,?_⟩
  intro ι J Φ L hc hl hList
  let Q:=P.filtered (show 0<n by omega)
  have hGsq i j m:incrementSelectedSourceScore T i j (Φ m)^2=
      (∫q,(T.F.chi i j q*Φ m (Q.f i q))^2∂Q.area i):=
    Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))
  have hLsq i j m:incrementSelectedLeadScore T i j (Φ m)^2=
      (∫q,‖Φ m (Q.f i q)•intrinsicTraceGradient (Q.M i) (T.F.chi i j) q‖^2∂Q.area i):=
    Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))
  let p i:=actualPoissonH1PN (Q.hM i) (incrementSelectedChargeGraph P (show 0<n by omega) i)
  let X i:=actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega) (incrementSelectedChargeGraph P (show 0<n by omega) i)
  let ξ i j m:=incrementActualProfileMultiplier T.F i j (Φ m)
  have hPsq i j m:(T.F.r i j*incrementSelectedPScore T i j (Φ m))^2=
      ∫q:S,((T.F.r i j)*ξ i j m q)^2*‖p i q‖^2∂ρ:=by
    unfold incrementSelectedPScore
    rw [mul_pow,Real.sq_sqrt (integral_nonneg (fun _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))),←integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun q=>?_)
    change T.F.r i j^2*(ξ i j m q^2*‖p i q‖^2)=_
    ring
  have hDsq i j m:(T.F.r i j*incrementSelectedDerivScore T i j (Φ m))^2=
      ∫q:S,((T.F.r i j)*‖gradient (radialExtension (ξ i j m)) q‖)^2*‖X i q‖^2∂ρ:=by
    unfold incrementSelectedDerivScore
    rw [mul_pow,Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _)),←integral_const_mul]
    apply integral_congr_ae (ae_of_all _ fun q=>?_)
    change T.F.r i j^2*(‖X i q‖*‖gradient (radialExtension (ξ i j m)) q‖)^2=_
    ring
  have hQsq i j m:incrementSelectedTensorScore T i j (Φ m)^2=∫q:S,(ξ i j m q)^2*‖X i q‖^2∂ρ:=
    Real.sq_sqrt (integral_nonneg (fun _=>mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have h0:=hGL J Φ hc hList
  refine ⟨?_,?_,?_,?_,?_⟩
  · filter_upwards [h0] with i hi
    simp_rw [hGsq]
    exact hi.1
  · filter_upwards [h0] with i hi
    simp_rw [hLsq]
    exact hi.2
  · filter_upwards [eventually_ge_atTop T.G.N] with i hi
    simp_rw [hPsq]
    exact hP i hi J Φ hc hList
  · simp_rw [hDsq]
    exact increment_selected_derivative_list_small T J Φ L hl hList
  · simp_rw [hQsq]
    exact increment_selected_multiplier_T_small T J Φ hc hList

end YauGap.Rotation
