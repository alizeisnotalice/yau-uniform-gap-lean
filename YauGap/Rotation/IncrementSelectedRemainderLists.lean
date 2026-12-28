module
public import YauGap.Rotation.IncrementSelectedMultiplierEnergy

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory Finset
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators ENNReal NNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Sampling YauGap.Limit YauGap.Normalization YauGap.Resolvent YauGap.Spectral
namespace YauGap.Rotation
variable {n:ℕ}{M:ℕ→Set (LocalAmbient n)}{hM:∀i,Hypersurface (M i)}{P:SelectedPhysicalData M hM}{hn:2≤n}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

/-- Fixed-list derivative error is little-o for all actual spatial
radii simultaneously. Only this negligible term may depend on the
fixed finite profile list. -/
theorem increment_selected_derivative_list_small (T:ActualSelectedSamplingFrame P hn)
    {ι:Type*}(J:Finset ι)(Φ:ι→ℝ→ℝ)(L:ι→ℝ≥0)
    (hΦ:∀m∈J,LipschitzWith (L m) (Φ m))(hList:∀t,∑m∈J,(Φ m t)^2≤1):
    Tendsto (fun i=>let Q:=P.filtered (show 0<n by omega)
      let X:=actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega) (incrementSelectedChargeGraph P (show 0<n by omega) i)
      (∑j∈T.F.I i,∑m∈J,∫q:S,((T.F.r i j)*‖gradient (radialExtension (incrementActualProfileMultiplier T.F i j (Φ m))) q‖)^2*‖X q‖^2∂ρ)/Q.σ i) atTop (𝓝 0):=by
  have hBound(m:ι)(hm:m∈J):∀t,|Φ m t|≤1:=by
    intro t
    have hs:Φ m t^2≤1:=(single_le_sum (fun k _=>sq_nonneg (Φ k t)) hm).trans (hList t)
    exact (abs_le.mpr ⟨by nlinarith,by nlinarith⟩)
  let Q:=P.filtered (show 0<n by omega)
  let X i:=actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega) (incrementSelectedChargeGraph P (show 0<n by omega) i)
  let e(i:ℕ)(j:ℤ)(m:ι):ℝ:=∫q:S,((T.F.r i j)*‖gradient (radialExtension (incrementActualProfileMultiplier T.F i j (Φ m))) q‖)^2*‖X i q‖^2∂ρ
  have h(m:ι)(hm:m∈J):Tendsto (fun i=>(∑j∈T.F.I i,e i j m)/Q.σ i) atTop (𝓝 0):=
    increment_selected_derivative_T_small T (Φ m) (hΦ m hm) (hBound m hm)
  have hS:=tendsto_finsetSum J (fun m hm=>h m hm)
  simp only [sum_const_zero] at hS
  refine hS.congr fun i=>?_
  change (∑m∈J,(∑j∈T.F.I i,e i j m)/Q.σ i)= (∑j∈T.F.I i,∑m∈J,e i j m)/Q.σ i
  rw [←Finset.sum_div,Finset.sum_comm]

/-- Haar normalized version of the undifferentiated multiplier energy.
It consumes the actual canonical regular tensor itself, not a freely
chosen volume density. -/
theorem increment_selected_multiplier_T_small (T:ActualSelectedSamplingFrame P hn)
    {ι:Type*}(J:Finset ι)(Φ:ι→ℝ→ℝ)(hΦ:∀m,Continuous (Φ m))(hList:∀t,∑m∈J,(Φ m t)^2≤1):
    Tendsto (fun i=>let Q:=P.filtered (show 0<n by omega)
      let X:=actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega) (incrementSelectedChargeGraph P (show 0<n by omega) i)
      (∑j∈T.F.I i,∑m∈J,∫q:S,(incrementActualProfileMultiplier T.F i j (Φ m) q)^2*‖X q‖^2∂ρ)/Q.σ i) atTop (𝓝 0):=by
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
    have hW:=increment_actual_multiplier_energy T.F i T.Lcpos J Φ hΦ hList μ _ hIntY (fun _=>sq_nonneg _)
    have hMap(j:ℤ)(m:ι):
        (∫q:V,(incrementActualProfileMultiplier T.F i j (Φ m) q)^2*‖Y i q‖^2∂μ)=
        ∫q:S,(incrementActualProfileMultiplier T.F i j (Φ m) q)^2*‖X i q‖^2∂ρ:=by
      have hMeas:Measurable (incrementActualProfileMultiplier T.F i j (Φ m)):=
        ((T.F.chi_measurable i j T.Lcpos).mul ((hΦ m).measurable.comp ((P.filtered (show 0<n by omega)).B i).measurable_value)).div
          (measurable_const.max ((P.filtered (show 0<n by omega)).B i).measurable_value)
      have hm:AEStronglyMeasurable (fun q:V=>(incrementActualProfileMultiplier T.F i j (Φ m) q)^2*‖Y i q‖^2) μ:=
        (hMeas.pow_const 2).aestronglyMeasurable.mul hIntY.aestronglyMeasurable
      change (∫q:V,(incrementActualProfileMultiplier T.F i j (Φ m) q)^2*‖Y i q‖^2∂Measure.map (Subtype.val:S→V) ρ)=_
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
