module
public import YauGap.Rotation.IncrementAngularMultiplierDerivative

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory Finset
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators ENNReal NNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Sampling YauGap.Limit YauGap.Normalization YauGap.Resolvent YauGap.Spectral
namespace YauGap.Rotation

variable {n:ℕ}{M:ℕ→Set (LocalAmbient n)}{hM:∀i,Hypersurface (M i)}{P:SelectedPhysicalData (n:=n) M hM}{hn:2≤n}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

/-- Summing actual derivative multipliers against a genuine Haar-volume
energy uses the real closed selected patch overlap, never a factor
counting the number of dyadic radii. -/
theorem angularIncrement_multiplier_derivative_energy (T:ActualSelectedSamplingFrame P hn)
    (Φ:ℝ→ℝ){L:ℝ≥0}(hΦ:LipschitzWith L Φ)(hBound:∀t,|Φ t|≤1):
    ∃ C:ℝ,0<C∧∀i (w:S→ℝ),Integrable w ρ→(∀q,0≤w q)→
      (∑j∈T.F.I i,∫q:S,((T.F.r i j)*‖gradient (radialExtension (angularIncrementActualProfileMultiplier T.F i j Φ)) q‖)^2*w q∂ρ)
        ≤C*(∫q:S,w q∂ρ):=by
  obtain ⟨C,hC,hD⟩:=angularIncrement_multiplier_derivative T Φ hΦ hBound
  let d:=1/(64*Real.exp T.Lc)
  have hd:0<d:=by dsimp[d];positivity
  have hdsmall:8*d*Real.exp T.Lc≤1/8:=by dsimp[d];field_simp [Real.exp_ne_zero];norm_num
  refine ⟨13*C^2,by positivity,?_⟩
  intro i w hw hw0
  let B(j:ℤ):Set S:=Subtype.val ⁻¹' angularIncrement_spatialS T d i j
  have hB(j:ℤ):MeasurableSet (B j):=isClosed_cthickening.measurableSet.preimage measurable_subtypeVal
  have hO:∀ᵐ q:S∂ρ,∑j∈T.F.I i,(B j).indicator (fun _=>(1:ℝ)) q≤13:=by
    apply ae_of_all
    intro q
    classical
    simp only [indicator_apply,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast angularIncrement_spatial_overlap T hd hdsmall i (q:V)
  let e(j:ℤ)(q:S):ℝ:=((T.F.r i j)*‖gradient (radialExtension (angularIncrementActualProfileMultiplier T.F i j Φ)) q‖)^2*w q
  have hp(j:ℤ)(hj:j∈T.F.I i)(q:S):e j q≤C^2*(B j).indicator w q:=by
    have hh:=hD i j hj q (mem_sphere_zero_iff_norm.mp q.property)
    by_cases h:q∈B j
    · rw [indicator_of_mem h]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (T.F.scale i j hj).1.le (norm_nonneg _)) hh.1 2) (hw0 q)
    · rw [indicator_of_notMem h]
      dsimp [e]
      rw [hh.2 d h,norm_zero,mul_zero,zero_pow (by norm_num:2≠0),zero_mul,mul_zero]
  have hMeas(j:ℤ):AEStronglyMeasurable (e j) ρ:=by
    have h:Measurable (gradient (radialExtension (angularIncrementActualProfileMultiplier T.F i j Φ))) :=
      (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.continuous.measurable.comp (measurable_fderiv ℝ _)
    exact (((measurable_const.mul (h.comp measurable_subtypeVal).norm).pow_const 2).aestronglyMeasurable.mul hw.aestronglyMeasurable)
  have hInt(j:ℤ)(hj:j∈T.F.I i):Integrable (e j) ρ:=by
    refine ((hw.indicator (hB j)).const_mul (C^2)).mono' (hMeas j) (ae_of_all _ fun q=>?_)
    rw [Real.norm_of_nonneg (by dsimp [e];exact mul_nonneg (sq_nonneg _) (hw0 q))]
    exact hp j hj q
  have hSum:=sum_setIntegral_le_of_ae_overlap (T.F.I i) ρ B w 13 (fun j _=>hB j) hw (ae_of_all _ hw0) hO
  calc
    _≤∑j∈T.F.I i,C^2*(∫q in B j,w q∂ρ):=by
      apply sum_le_sum
      intro j hj
      have h:=integral_mono (hInt j hj) ((hw.indicator (hB j)).const_mul (C^2)) (hp j hj)
      rw [integral_const_mul,integral_indicator (hB j)] at h
      exact h
    _=C^2*(∑j∈T.F.I i,∫q in B j,w q∂ρ):=by rw [Finset.mul_sum]
    _≤C^2*(13*(∫q:S,w q∂ρ)):=mul_le_mul_of_nonneg_left hSum (sq_nonneg _)
    _=_:=by ring

/-- Literal selected regular-Hessian multiplied by the derivative of
one fixed profile, with the required o(σ) scale. -/
theorem angularIncrement_derivative_T_small (T:ActualSelectedSamplingFrame P hn)
    (Φ:ℝ→ℝ){L:ℝ≥0}(hΦ:LipschitzWith L Φ)(hBound:∀t,|Φ t|≤1):
    Tendsto (fun i=>let Q:=P.filtered (show 0<n by omega)
      let X:=actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega) (incrementSelectedChargeGraph P (show 0<n by omega) i)
      (∑j∈T.F.I i,∫q:S,((T.F.r i j)*‖gradient (radialExtension (angularIncrementActualProfileMultiplier T.F i j Φ)) q‖)^2*‖X q‖^2∂ρ)/Q.σ i) atTop (𝓝 0):=by
  obtain ⟨C,hC,hEst⟩:=angularIncrement_multiplier_derivative_energy T Φ hΦ hBound
  have hSmall:=increment_selected_H1_tensor_small P (show 0<n by omega)
  let Q:=P.filtered (show 0<n by omega)
  let X i:=actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega) (incrementSelectedChargeGraph P (show 0<n by omega) i)
  have hU:Tendsto (fun i=>C*(‖X i‖^2/Q.σ i)) atTop (𝓝 0):=by simpa [X,Q] using hSmall.const_mul C
  refine squeeze_zero (fun i=>?_ ) (fun i=>?_ ) hU
  · dsimp only
    apply div_nonneg _ (Q.hσ i).le
    exact sum_nonneg fun _ _=>integral_nonneg fun _=>mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · dsimp only
    have hInt:Integrable (fun q:S=>‖X i q‖^2) ρ:=(Lp.memLp (X i)).integrable_norm_pow (by decide)
    have h:=hEst i _ hInt (fun _=>sq_nonneg _)
    have hNorm:(∫q:S,‖X i q‖^2∂ρ)=‖X i‖^2:=by rw [←real_inner_self_eq_norm_sq,L2.inner_def];simp [real_inner_self_eq_norm_sq]
    rw [hNorm] at h
    exact (div_le_div_of_nonneg_right h (Q.hσ i).le).trans_eq (by ring)

end YauGap.Rotation
