module
public import YauGap.Rotation.IncrementSelectedRemainderLists

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory Finset
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators ENNReal NNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Sampling YauGap.Limit YauGap.Normalization YauGap.Resolvent YauGap.Spectral
namespace YauGap.Rotation
variable {n:ℕ}{M:ℕ→Set (LocalAmbient n)}{hM:∀i,Hypersurface (M i)}{P:SelectedPhysicalData M hM}{hn:2≤n}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

/-- The real selected centered normal-pair charge has exactly zero
compensation. Its genuine normalized canonical tensor has zero trace. -/
theorem increment_selected_H1_trace_zero (i:ℕ):
    let Q:=P.filtered (show 0<n by omega)
    ∀ᵐ q:S∂ρ,actualTensorTraceCLM n (actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega)
      (incrementSelectedChargeGraph P (show 0<n by omega) i) q)=0:=by
  let Q:=P.filtered (show 0<n by omega)
  let F:=incrementSelectedScaledCharge P (show 0<n by omega) i
  let B:=incrementSelectedChargeGraph P (show 0<n by omega) i
  have h:=actualPoissonH1TN_geometry (Q.hM i) (Q.hc i) (show 0<n by omega) B
  have h0:spherePoissonCompensation B.val.fst=0:=by
    change spherePoissonCompensation (surfaceL2 (Q.hM i) F.b F.hb.continuous)=0
    rw [actual_poisson_compensation_eq (Q.hM i) (Q.hc i) F,mul_zero]
  exact h.mono fun _ hq=>hq.2.2.trans h0

/-- Exact normalized Haar-volume version of the selected physical
radius-weighted p estimate. True canonical p=σ∇w is used, and the
normalizing scalar multiplies the bound without changing its order. -/
theorem increment_selected_normalized_p_energy (T:ActualSelectedSamplingFrame P hn):
    ∃ C:ℝ,0<C∧∀i (hi:T.G.N ≤ i) {ι:Type*}(J:Finset ι)(Φ:ι→ℝ→ℝ),
      (∀m,Continuous (Φ m))→(∀v,∑m∈J,(Φ m v)^2≤1)→
      let Q:=P.filtered (show 0<n by omega)
      let p:=actualPoissonH1PN (Q.hM i) (incrementSelectedChargeGraph P (show 0<n by omega) i)
      (∑j∈T.F.I i,∑m∈J,∫q:S,((T.F.r i j)*incrementActualProfileMultiplier T.F i j (Φ m) q)^2*‖p q‖^2∂ρ)
        ≤C*(Q.σ i)^2:=by
  let Q:=P.filtered (show 0<n by omega)
  let W:ℝ:=(roundVolume n).real univ
  have hW:0<W:=roundVolume_mass_pos n
  obtain ⟨C,hC,hEst⟩:=increment_actual_local_p_energy (projectorVariable_frameContact T) hn T.a_pos T.Cpos T.Kpos T.δpos T.cap_pos (T.cap_small.trans (by norm_num)) T.εpos T.Lcpos
  refine ⟨W⁻¹*C,mul_pos (inv_pos.mpr hW) hC,?_⟩
  intro i hi ι J Φ hΦ hList
  let p:=actualPoissonH1PN (Q.hM i) (incrementSelectedChargeGraph P (show 0<n by omega) i)
  let p0:=incrementSelectedPhysicalGradient P (show 0<n by omega) i
  have hp:(p:S→V)=ᵐ[ρ]fun q=>p0 q:=increment_selected_H1_p_ae P (show 0<n by omega) i
  let e(j:ℤ)(m:ι)(q:V):ℝ:=((T.F.r i j)*incrementActualProfileMultiplier T.F i j (Φ m) q)^2*‖p0 q‖^2
  have hP0:Measurable p0:=by
    change Measurable ((fun _:V=>Q.σ i) • glueSphereRegions (Q.M i) (Q.c i) (roundGradient∘(Q.A i).chambers))
    unfold glueSphereRegions
    exact measurable_const.smul ((continuous_roundGradient (((Q.A i).smooth false).of_le (by simp))).measurable.piecewise
      ((Q.hc i).region_measurable (Q.hM i) false) (continuous_roundGradient (((Q.A i).smooth true).of_le (by simp))).measurable)
  have hMap(j:ℤ)(m:ι):
      (∫q:S,((T.F.r i j)*incrementActualProfileMultiplier T.F i j (Φ m) q)^2*‖p q‖^2∂ρ)=
      W⁻¹*(∫q:V,e j m q∂sphereVolume n):=by
    have hMeas:Measurable (incrementActualProfileMultiplier T.F i j (Φ m)):=
      ((T.F.chi_measurable i j T.Lcpos).mul ((hΦ m).measurable.comp (Q.B i).measurable_value)).div
        (measurable_const.max (Q.B i).measurable_value)
    have he:Measurable (e j m):=((measurable_const.mul hMeas).pow_const 2).mul (hP0.norm.pow_const 2)
    have hI:=integral_sphericalProbability_ambient_ae (e j m) he.aestronglyMeasurable
    refine (integral_congr_ae (hp.mono fun q hq=>?_)).trans hI
    change _*‖p q‖^2=e j m q
    rw [hq]
  have h:=hEst i hi J Φ hΦ hList
  change (∑j∈T.F.I i,∑m∈J,∫q:V,e j m q∂sphereVolume n)≤C*(Q.σ i)^2 at h
  change (∑j∈T.F.I i,∑m∈J,∫q:S,((T.F.r i j)*incrementActualProfileMultiplier T.F i j (Φ m) q)^2*‖p q‖^2∂ρ)≤W⁻¹*C*(Q.σ i)^2
  simp_rw [hMap,←Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hW.le)).trans_eq (by ring)

end YauGap.Rotation
