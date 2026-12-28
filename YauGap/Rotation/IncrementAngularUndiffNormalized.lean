module
public import YauGap.Rotation.IncrementSelectedPhysicalNormalizedBudget
public import YauGap.Rotation.IncrementAngularFixedPhysical
public import YauGap.Rotation.IncrementAngularUndiffGradient

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory Finset
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators ENNReal NNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Sampling YauGap.Limit YauGap.Normalization YauGap.Resolvent YauGap.Spectral
namespace YauGap.Rotation
variable {n:ℕ}{M:ℕ→Set (LocalAmbient n)}{hM:∀i,Hypersurface (M i)}{P:SelectedPhysicalData M hM}{hn:2≤n}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

/-- Exact normalized Haar-volume version of the selected physical
radius-weighted p estimate. True canonical p=σ∇w is used, and the
normalizing scalar multiplies the bound without changing its order. -/
theorem angularIncrement_selected_normalized_p_energy (T:ActualSelectedSamplingFrame P hn):
    ∃ C:ℝ,0<C∧∀i (hi:T.G.N ≤ i) {ι:Type*}(J:Finset ι)(Φ:ι→ℝ→ℝ),
      (∀m,Continuous (Φ m))→(∀v,∑m∈J,(Φ m v)^2≤1)→
      let Q:=P.filtered (show 0<n by omega)
      let p:=actualPoissonH1PN (Q.hM i) (incrementSelectedChargeGraph P (show 0<n by omega) i)
      (∑j∈T.F.I i,∑m∈J,∫q:S,((T.F.r i j)*angularIncrementActualProfileMultiplier T.F i j (Φ m) q)^2*‖p q‖^2∂ρ)
        ≤C*(Q.σ i)^2:=by
  let Q:=P.filtered (show 0<n by omega)
  let W:ℝ:=(roundVolume n).real univ
  have hW:0<W:=roundVolume_mass_pos n
  obtain ⟨C,hC,hEst⟩:=angularIncrement_actual_local_p_energy (projectorVariable_frameContact T) hn T.a_pos T.Cpos T.Kpos T.δpos T.cap_pos (T.cap_small.trans (by norm_num)) T.εpos T.Lcpos
  refine ⟨W⁻¹*C,mul_pos (inv_pos.mpr hW) hC,?_⟩
  intro i hi ι J Φ hΦ hList
  let p:=actualPoissonH1PN (Q.hM i) (incrementSelectedChargeGraph P (show 0<n by omega) i)
  let p0:=incrementSelectedPhysicalGradient P (show 0<n by omega) i
  have hp:(p:S→V)=ᵐ[ρ]fun q=>p0 q:=increment_selected_H1_p_ae P (show 0<n by omega) i
  let e(j:ℤ)(m:ι)(q:V):ℝ:=((T.F.r i j)*angularIncrementActualProfileMultiplier T.F i j (Φ m) q)^2*‖p0 q‖^2
  have hP0:Measurable p0:=by
    change Measurable ((fun _:V=>Q.σ i) • glueSphereRegions (Q.M i) (Q.c i) (roundGradient∘(Q.A i).chambers))
    unfold glueSphereRegions
    exact measurable_const.smul ((continuous_roundGradient (((Q.A i).smooth false).of_le (by simp))).measurable.piecewise
      ((Q.hc i).region_measurable (Q.hM i) false) (continuous_roundGradient (((Q.A i).smooth true).of_le (by simp))).measurable)
  have hMap(j:ℤ)(m:ι):
      (∫q:S,((T.F.r i j)*angularIncrementActualProfileMultiplier T.F i j (Φ m) q)^2*‖p q‖^2∂ρ)=
      W⁻¹*(∫q:V,e j m q∂sphereVolume n):=by
    have hMeas:Measurable (angularIncrementActualProfileMultiplier T.F i j (Φ m)):=
      (((T.F.Aroot_measurable_actual i j T.Lcpos).pow_const 2).mul ((hΦ m).measurable.comp (Q.B i).measurable_value)).div
        (measurable_const.max (Q.B i).measurable_value)
    have he:Measurable (e j m):=((measurable_const.mul hMeas).pow_const 2).mul (hP0.norm.pow_const 2)
    have hI:=integral_sphericalProbability_ambient_ae (e j m) he.aestronglyMeasurable
    refine (integral_congr_ae (hp.mono fun q hq=>?_)).trans hI
    change _*‖p q‖^2=e j m q
    rw [hq]
  have h:=hEst i hi J Φ hΦ hList
  change (∑j∈T.F.I i,∑m∈J,∫q:V,e j m q∂sphereVolume n)≤C*(Q.σ i)^2 at h
  change (∑j∈T.F.I i,∑m∈J,∫q:S,((T.F.r i j)*angularIncrementActualProfileMultiplier T.F i j (Φ m) q)^2*‖p q‖^2∂ρ)≤W⁻¹*C*(Q.σ i)^2
  simp_rw [hMap,←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hW.le)).trans_eq (by ring)

/-- Haar normalized version of the undifferentiated multiplier energy.
It consumes the actual canonical regular tensor itself, not a freely
chosen volume density. -/
theorem angularIncrement_selected_multiplier_T_small (T:ActualSelectedSamplingFrame P hn)
    {ι:Type*}(J:Finset ι)(Φ:ι→ℝ→ℝ)(hΦ:∀m,Continuous (Φ m))(hList:∀t,∑m∈J,(Φ m t)^2≤1):
    Tendsto (fun i=>let Q:=P.filtered (show 0<n by omega)
      let X:=actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega) (incrementSelectedChargeGraph P (show 0<n by omega) i)
      (∑j∈T.F.I i,∑m∈J,∫q:S,(angularIncrementActualProfileMultiplier T.F i j (Φ m) q)^2*‖X q‖^2∂ρ)/Q.σ i) atTop (𝓝 0):=by
  let Q:=P.filtered (show 0<n by omega)
  let F i:=incrementSelectedScaledCharge P (show 0<n by omega) i
  let X i:=actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega) (incrementSelectedChargeGraph P (show 0<n by omega) i)
  let Y i:=actualCanonicalPoissonT (Q.hM i) (Q.hc i) (show 0<n by omega) (F i).b (F i).hb
  have hXY(i:ℕ):(X i:S→CovariantTensor n)=ᵐ[ρ]fun q=>Y i q:=by
    rw [show X i=normalizedVolumeL2 (Y i) from increment_selected_H1_tensor P (show 0<n by omega) i]
    exact normalizedVolumeL2_ae _
  have hS:=increment_selected_H1_tensor_small P (show 0<n by omega)
  have hU:Tendsto (fun i=>64*(‖X i‖^2/Q.σ i)) atTop (𝓝 0):=by simpa [X,Q] using hS.const_mul (64:ℝ)
  refine squeeze_zero (fun i=>?_) (fun i=>?_) hU
  · dsimp only
    exact div_nonneg (sum_nonneg fun _ _=>sum_nonneg fun _ _=>integral_nonneg fun _=>mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Q.hσ i).le
  · dsimp only
    let μ:=Measure.map (Subtype.val:S→V) ρ
    have hIntY:Integrable (fun q:V=>‖Y i q‖^2) μ:=by
      rw [show μ= (roundVolume n Set.univ)⁻¹ • sphereVolume n from sphericalProbability_map_ambient]
      exact ((Lp.memLp (Y i)).integrable_norm_pow (by decide)).smul_measure (ENNReal.inv_ne_top.mpr (by exact (ENNReal.toReal_pos_iff.mp (roundVolume_mass_pos n)).1.ne'))
    have hW:=angularIncrement_actual_multiplier_energy T.F i T.Lcpos J Φ hΦ hList μ _ hIntY (fun _=>sq_nonneg _)
    have hMap(j:ℤ)(m:ι):
        (∫q:V,(angularIncrementActualProfileMultiplier T.F i j (Φ m) q)^2*‖Y i q‖^2∂μ)=
        ∫q:S,(angularIncrementActualProfileMultiplier T.F i j (Φ m) q)^2*‖X i q‖^2∂ρ:=by
      have hMeas:Measurable (angularIncrementActualProfileMultiplier T.F i j (Φ m)):=
        (((T.F.Aroot_measurable_actual i j T.Lcpos).pow_const 2).mul ((hΦ m).measurable.comp ((P.filtered (show 0<n by omega)).B i).measurable_value)).div
          (measurable_const.max ((P.filtered (show 0<n by omega)).B i).measurable_value)
      have hm:AEStronglyMeasurable (fun q:V=>(angularIncrementActualProfileMultiplier T.F i j (Φ m) q)^2*‖Y i q‖^2) μ:=
        (hMeas.pow_const 2).aestronglyMeasurable.mul hIntY.aestronglyMeasurable
      change (∫q:V,(angularIncrementActualProfileMultiplier T.F i j (Φ m) q)^2*‖Y i q‖^2∂Measure.map (Subtype.val:S→V) ρ)=_
      rw [integral_map measurable_subtypeVal.aemeasurable hm]
      apply integral_congr_ae
      filter_upwards [hXY i] with q hq
      change _*‖Y i q‖^2=_*‖X i q‖^2
      rw [hq]
    have hNorm:(∫q:V,‖Y i q‖^2∂μ)=‖X i‖^2:=by
      rw [integral_map measurable_subtypeVal.aemeasurable hIntY.aestronglyMeasurable]
      have h:(∫q:S,‖Y i q‖^2∂ρ)=∫q:S,‖X i q‖^2∂ρ:=
        integral_congr_ae ((hXY i).mono (fun q hq=>by change ‖Y i q‖^2=‖X i q‖^2;rw [hq]))
      change (∫q:S,‖Y i q‖^2∂ρ)=_
      rw [h,←real_inner_self_eq_norm_sq,L2.inner_def]
      simp
    simp_rw [hMap,hNorm] at hW
    exact (div_le_div_of_nonneg_right hW (Q.hσ i).le).trans_eq (by ring)


end YauGap.Rotation
