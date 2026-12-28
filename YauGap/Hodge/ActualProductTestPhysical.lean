module

public import YauGap.Hodge.ActualProductTestApprox
public import YauGap.Hodge.GlobalTangentialApproxPhysical

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ} {M:Set (E (n+2))} {ι:Type*} [Fintype ι]

theorem actualProduct_L2_norm_sq {X V:Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {μ:Measure X}
    (ζ:Lp V 2 μ) {p:X→V} (hζ:(ζ:X→V)=ᵐ[μ] p):
    ‖ζ‖^2=∫x,‖p x‖^2 ∂μ:=by
  rw[←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards[hζ] with x hx
  rw[real_inner_self_eq_norm_sq,hx]

/-- Actual physical exterior/trace/value budgets from the weak product
one-form: smooth approximants are chosen at each given fixed wall;
their final bounds depend only on the physical weak budgets. -/
theorem actualProduct_form_physical (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    (a b:ι→E (n+2)→ℝ) (Ka Kb:ι→ℝ≥0)
    (ha:∀i,LipschitzWith (Ka i) (a i)) (hb:∀i,LipschitzWith (Kb i) (b i))
    {κ σ C:ℝ} (hκ:0<κ) (hσ:0<σ) (hC:0≤C)
    (hTrace:κ*(∫x,‖actualProductTrace M a b x‖^2 ∂surfaceMeasure M)≤C)
    (hValue:σ*(∫x,‖actualProductForm a b x‖^2 ∂sphereVolume n)≤C)
    (hExterior:σ*(∫x,actualProductExteriorEnergy a b x ∂sphereVolume n)≤C):
    ∃(V:ℕ→E (n+2)→E (n+2)) (hV:∀k,ContDiff ℝ ∞ (V k))
      (ζ:Lp (E (n+2)) 2 (sphereVolume n)) (η:Lp (E (n+2)) 2 (surfaceMeasure M)),
      (ζ:E (n+2)→E (n+2))=ᵐ[sphereVolume n] actualProductForm a b ∧
      (η:E (n+2)→E (n+2))=ᵐ[surfaceMeasure M] actualProductTrace M a b ∧
      Tendsto (fun k=>oneFormValueL2 n (oneFormJetL2 (V k) (hV k))) atTop (𝓝 ζ) ∧
      Tendsto (fun k=>surfaceTangentFieldL2 hM (V k) (hV k)) atTop (𝓝 η) ∧
      (∀ᶠ k in atTop,physicalHodgeBudget hM κ σ (hV k)≤actualTangentialApproxBudget n C)∧
      (∀ᶠ k in atTop,Real.sqrt (σ*(∫x,exteriorEnergy (V k) x ∂sphereVolume n))≤actualTangentialApproxBudget n C)∧
      (∀ᶠ k in atTop,Real.sqrt σ*‖oneFormValueL2 n (oneFormJetL2 (V k) (hV k))‖≤actualTangentialApproxBudget n C):=by
  let P (i:ι):=Classical.choice (actualProduct_scalar_data hM hc (a i) (ha i))
  let Q (i:ι):=Classical.choice (actualProduct_scalar_data hM hc (b i) (hb i))
  obtain ⟨V,hV,ζ,η,hζ,hη,hζL,hηL,hExt⟩:=actualProduct_form_approx_data hM a b P Q
  let K:=actualTangentialApproxBudget n C
  let U j:=oneFormValueL2 n (oneFormJetL2 (V j) (hV j))
  let T j:=surfaceTangentFieldL2 hM (V j) (hV j)
  have hVT:∀ᶠ j in atTop,σ*‖U j‖^2≤C+1:=by
    have hh:σ*‖ζ‖^2<C+1:=by rw[actualProduct_L2_norm_sq ζ hζ];linarith
    exact ((((hζL.norm.pow 2).const_mul σ).eventually (gt_mem_nhds hh))).mono fun _ h=>h.le
  have hTT:∀ᶠ j in atTop,κ*‖T j‖^2≤C+1:=by
    have hh:κ*‖η‖^2<C+1:=by rw[actualProduct_L2_norm_sq η hη];linarith
    exact ((((hηL.norm.pow 2).const_mul κ).eventually (gt_mem_nhds hh))).mono fun _ h=>h.le
  have hET:∀ᶠ j in atTop,σ*(∫ x,exteriorEnergy (V j) x ∂sphereVolume n)≤C+1:=by
    have hh:σ*(∫x,actualProductExteriorEnergy a b x ∂sphereVolume n)<C+1:=by linarith
    exact ((hExt.const_mul σ).eventually (gt_mem_nhds hh)).mono fun _ h=>h.le
  have hK:Real.sqrt (C+1)≤K:=by
    dsimp[K,actualTangentialApproxBudget]
    nlinarith only[mul_nonneg (show 0≤3+((n:ℝ)/4+n)+((n:ℝ)+4) by positivity) (show 0≤C+1 by positivity)]
  refine ⟨V,hV,ζ,η,hζ,hη,hζL,hηL,?_,?_,?_⟩
  · filter_upwards[hVT,hTT,hET] with j hVj hTj hEj
    unfold physicalHodgeBudget actualTangentialApproxBudget
    have h1:=mul_le_mul_of_nonneg_left hTj (show 0≤(3:ℝ) by positivity)
    have h2:=mul_le_mul_of_nonneg_left hVj (show 0≤(n:ℝ)/4+n by positivity)
    have h3:=mul_le_mul_of_nonneg_left hEj (show 0≤(n:ℝ)+4 by positivity)
    change 3*κ*‖T j‖^2+((n:ℝ)/4+n)*σ*‖U j‖^2+((n:ℝ)+4)*σ*(∫x,exteriorEnergy (V j) x ∂sphereVolume n)≤_
    nlinarith only[h1,h2,h3,Real.sqrt_nonneg (C+1)]
  · filter_upwards[hET] with j hj
    exact (Real.sqrt_le_sqrt hj).trans hK
  · filter_upwards[hVT] with j hj
    have hBd:Real.sqrt σ*‖U j‖≤Real.sqrt (C+1):=by
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rw[mul_pow,Real.sq_sqrt hσ.le,Real.sq_sqrt (by linarith)]
      exact hj
    exact hBd.trans hK

end YauGap.Hodge
