module

public import YauGap.Hodge.ActualProductTestGlobalScalar
public import YauGap.Hodge.GlobalTangentialApprox

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling

/-- Actual strong L² convergence from a pointwise limit and a uniform
integrable bound on a fixed finite measure space. -/
theorem actualProduct_L2_of_uniform_ae {X V:Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {μ:Measure X} [IsFiniteMeasure μ]
    (U:ℕ→Lp V 2 μ) (p:X→V) {C:ℝ}
    (hLim:∀ᵐ x∂μ,Tendsto (fun k=>U k x) atTop (𝓝 (p x)))
    (hBound:∀k,∀ᵐ x∂μ,‖U k x‖≤C):
    ∃ζ:Lp V 2 μ,(ζ:X→V)=ᵐ[μ] p ∧ Tendsto U atTop (𝓝 ζ):=by
  have hpMeas:AEStronglyMeasurable p μ:=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j=>Lp.aestronglyMeasurable (U j)) hLim
  have hpBd:∀ᵐ x∂μ,‖p x‖≤C:=by
    filter_upwards[hLim,ae_all_iff.mpr hBound] with x hx hb
    exact le_of_tendsto hx.norm (Eventually.of_forall hb)
  let hp:MemLp p 2 μ:=MemLp.of_bound hpMeas C hpBd
  let ζ:=hp.toLp p
  have hζ:(ζ:X→V)=ᵐ[μ] p:=hp.coeFn_toLp
  have hSqLim:Tendsto (fun j=>∫ x,‖U j x-p x‖^2 ∂μ) atTop (𝓝 0):=by
    have h0:(∫ _:X,(0:ℝ) ∂μ)=0:=integral_zero _ _
    rw[←h0]
    apply tendsto_integral_of_dominated_convergence (fun _=>(2*C)^2)
    · intro j
      exact (((Lp.aestronglyMeasurable (U j)).sub hpMeas).norm.aemeasurable.pow_const (2:ℕ)).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      filter_upwards[hBound j,hpBd] with x hx hpx
      rw[Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) _
    · filter_upwards[hLim] with x hx
      have h:=(hx.sub (tendsto_const_nhds (x:=p x))).norm.pow 2
      simpa only[sub_self,norm_zero,zero_pow (by decide:(2:ℕ)≠0)] using h
  have hnSq (j:ℕ):‖U j-ζ‖^2=∫ x,‖U j x-p x‖^2 ∂μ:=by
    rw[←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards[Lp.coeFn_sub (U j) ζ,hζ] with x h1 h2
    rw[h1,Pi.sub_apply,h2,real_inner_self_eq_norm_sq]
  have hNormSq:=hSqLim.congr (fun j=>(hnSq j).symm)
  have hNorm:Tendsto (fun j=>‖U j-ζ‖) atTop (𝓝 0):=by
    have h:=Real.continuous_sqrt.continuousAt.tendsto.comp hNormSq
    simpa only[Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h
  exact ⟨ζ,hζ,tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr hNorm)⟩

end YauGap.Hodge
