module
public import YauGap.Rotation.IncrementGroupedActualVolume

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory Finset
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators ENNReal NNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Sampling YauGap.Limit YauGap.Normalization
namespace YauGap.Rotation

variable {n:ℕ} {Ms:ℕ→Set (E (n+2))} {hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs} {hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ} {L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}

/-- Actual physical σ times the regular chamber gradient w in §5. -/
def incrementSelectedPhysicalGradient (P:SelectedPhysicalData Ms hMs)(hn:0<n)(i:ℕ)(q:E (n+2)):=
  let Q:=P.filtered hn
  Q.σ i • glueSphereRegions (Q.M i) (Q.c i) (roundGradient ∘ (Q.A i).chambers) q

/-- Original local p_f contribution summed across the true selected radii
and finite profile list. Uses the actual geometry and not an independent
volume/support budget. The leading constant is list-independent. -/
theorem increment_actual_local_p_energy (T:ActualSpatialContactFamily G a C Lc ε)
    (hn2:2≤n)(ha:0<a)(hC:0<C)(hK:0<K)(hδ:0<δ)(hcap:0<cap)(hcap1:cap≤1)(hε:0<ε)(hLc:0<Lc):
    ∃ B0:ℝ,0<B0∧∀ i (hi : G.N ≤ i) {ι:Type*}(J:Finset ι)(Φ:ι→ℝ→ℝ),
      (∀m,Continuous (Φ m))→(∀v,∑m∈J,(Φ m v)^2≤1)→
      (∑j∈T.F.I i,∑m∈J,∫q,((T.F.r i j)*incrementActualProfileMultiplier T.F i j (Φ m) q)^2*
        ‖incrementSelectedPhysicalGradient P hn i q‖^2∂sphereVolume n)≤B0*((P.filtered hn).σ i)^2:=by
  obtain ⟨τ,b₀,D,hτ,hτ16,hb₀,hD,hLocal⟩:=T.actualSpatial_local_physical hn2 ha hC hK hδ hcap hcap1 hε
  let W:ℝ:=(sphereVolume n).real univ
  refine ⟨64*D^2*W,by have hw:=sphereVolume_mass_pos n;dsimp [W];positivity,?_⟩
  intro i hi ι J Φ hΦ hList
  let Q:=P.filtered hn
  let μ:=sphereVolume n
  let : IsFiniteMeasure μ := finite_sphereVolume n
  let p:=incrementSelectedPhysicalGradient P hn i
  let V:=((P.filtered hn).B i).value
  let d:=fun q=>max (1/4:ℝ) (V q)
  have hd(q:E (n+2)):0<d q:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hdI(q:E (n+2)):((d q)^2)⁻¹≤16:=by
    apply (inv_le_comm₀ (pow_pos (hd q) 2) (by norm_num:0<(16:ℝ))).2
    have hdm:(d q)^2≥(1/4:ℝ)^2:=pow_le_pow_left₀ (by norm_num) (le_max_left _ _) 2
    norm_num
    linarith
  have hqAE:∀ᵐ q∂μ,q∈unitSphere n∧q∉Q.M i:=by
    have hS:∀ᵐ q∂μ,q∈unitSphere n:=ae_restrict_mem (μ:=μHE[n+1]) (isCompact_unitSphere n).measurableSet
    have hM:∀ᵐ q∂μ,q∉Q.M i:=ae_iff.2 (by simpa using sphereVolume_interface_null (Q.hM i))
    exact hS.and hM
  have hlocal(q:E (n+2))(hq:q∈unitSphere n)(hqM:q∉Q.M i)(j:ℤ)(hj:j∈T.F.I i)(hχ:T.F.chi i j q≠0):
      T.F.r i j*‖p q‖≤D*Q.σ i:=by
    obtain ⟨Δ,hΔ,hΔ0,hΔD,hGrowth,hCharge,hGrad⟩:=hLocal i hi j hj q hq (Or.inl hχ)
    have hqr:q∈region (Q.M i) (Q.c i) false∪region (Q.M i) (Q.c i) true:=by
      rw [region_union];exact ⟨mem_sphere_zero_iff_norm.mpr hq,hqM⟩
    have he:∃s,q∈region (Q.M i) (Q.c i) s:=by rcases hqr with h|h;exact ⟨false,h⟩;exact ⟨true,h⟩
    obtain ⟨s,hs⟩:=he
    have hr:0<T.F.r i j:=(T.F.scale i j hj).1
    have hG: T.F.r i j*‖roundGradient ((Q.A i).chambers s) q‖≤D:=
      (hGrad s q hs (mem_ball_self (mul_pos hb₀ hr))).1
    change T.F.r i j*‖Q.σ i • glueSphereRegions (Q.M i) (Q.c i) (roundGradient ∘ (Q.A i).chambers) q‖≤D*Q.σ i
    rw [eqOn_glueSphereRegions (roundGradient ∘ (Q.A i).chambers) s hs,norm_smul,Real.norm_eq_abs,abs_of_pos (Q.hσ i)]
    change T.F.r i j*(Q.σ i*‖roundGradient ((Q.A i).chambers s) q‖)≤D*Q.σ i
    nlinarith [mul_le_mul_of_nonneg_right hG (Q.hσ i).le]
  let e(j:ℤ)(m:ι)(q:E (n+2)):ℝ:=((T.F.r i j)*incrementActualProfileMultiplier T.F i j (Φ m) q)^2*‖p q‖^2
  have hBound(q:E (n+2))(hq:q∈unitSphere n)(hqM:q∉Q.M i)(j:ℤ)(hj:j∈T.F.I i)(m:ι):
      e j m q≤16*D^2*(Q.σ i)^2*(T.F.chi i j q)^2*(Φ m (V q))^2:=by
    by_cases hχ:T.F.chi i j q=0
    · simp [e,incrementActualProfileMultiplier,hχ]
    · have hP:=pow_le_pow_left₀ (show 0≤T.F.r i j*‖p q‖ from mul_nonneg (T.F.scale i j hj).1.le (norm_nonneg _)) (hlocal q hq hqM j hj hχ) 2
      have hP':(T.F.r i j*‖p q‖)^2≤D^2*(Q.σ i)^2:=by simpa only [mul_pow] using hP
      unfold e incrementActualProfileMultiplier
      change (T.F.r i j*(T.F.chi i j q*Φ m (V q)/d q))^2*‖p q‖^2≤_
      rw [show (T.F.r i j*(T.F.chi i j q*Φ m (V q)/d q))^2*‖p q‖^2=
        ((T.F.r i j)*‖p q‖)^2*(T.F.chi i j q)^2*(Φ m (V q))^2*((d q)^2)⁻¹ by
          simp only [mul_pow,div_pow,div_eq_mul_inv];ring]
      calc
        _≤D^2*(Q.σ i)^2*(T.F.chi i j q)^2*(Φ m (V q))^2*((d q)^2)⁻¹:=by
          gcongr
        _≤D^2*(Q.σ i)^2*(T.F.chi i j q)^2*(Φ m (V q))^2*16:=
          mul_le_mul_of_nonneg_left (hdI q) (by positivity)
        _=_:=by ring
  have hAll:∀ᵐ q∂μ,∑j∈T.F.I i,∑m∈J,e j m q≤64*D^2*(Q.σ i)^2:=by
    filter_upwards [hqAE] with q hq
    calc
      _≤∑j∈T.F.I i,∑m∈J,16*D^2*(Q.σ i)^2*(T.F.chi i j q)^2*(Φ m (V q))^2:=
        sum_le_sum fun j hj=>sum_le_sum fun m hm=>hBound q hq.1 hq.2 j hj m
      _≤∑j∈T.F.I i,16*D^2*(Q.σ i)^2*(T.F.chi i j q)^2:=by
        apply sum_le_sum
        intro j hj
        rw [←Finset.mul_sum]
        exact mul_le_of_le_one_right (by positivity) (hList (V q))
      _≤_:=by
        rw [←Finset.mul_sum]
        have h:=mul_le_mul_of_nonneg_left (increment_actual_cutoff_sq_sum T.F i q) (show 0≤16*D^2*(Q.σ i)^2 by positivity)
        convert h using 1 <;> ring
  have hpMeas:Measurable p:=by
    change Measurable ((fun _ : E (n+2)=>Q.σ i) • (glueSphereRegions (Q.M i) (Q.c i) (roundGradient ∘ (Q.A i).chambers)))
    unfold glueSphereRegions
    exact measurable_const.smul ((continuous_roundGradient (((Q.A i).smooth false).of_le (by simp))).measurable.piecewise
      ((Q.hc i).region_measurable (Q.hM i) false) (continuous_roundGradient (((Q.A i).smooth true).of_le (by simp))).measurable)
  have hMeas(j:ℤ)(m:ι):Measurable (incrementActualProfileMultiplier T.F i j (Φ m)):=
    ((T.F.chi_measurable i j hLc).mul ((hΦ m).measurable.comp ((P.filtered hn).B i).measurable_value)).div
      (measurable_const.max ((P.filtered hn).B i).measurable_value)
  have heMeas(j:ℤ)(m:ι):Measurable (e j m):=
    ((measurable_const.mul (hMeas j m)).pow_const 2).mul (hpMeas.norm.pow_const 2)
  have hInt(j:ℤ)(hj:j∈T.F.I i)(m:ι)(hm:m∈J):Integrable (e j m) μ:=by
    apply (integrable_const (64*D^2*(Q.σ i)^2:ℝ)).mono' (heMeas j m).aestronglyMeasurable
    filter_upwards [hAll] with q hq
    rw [Real.norm_of_nonneg (by dsimp [e];positivity)]
    have h0(j':ℤ)(m':ι):0≤e j' m' q:=by dsimp [e];positivity
    exact ((single_le_sum (fun k _=>h0 j k) hm).trans (single_le_sum (fun k _=>sum_nonneg (fun l _=>h0 k l)) hj)).trans hq
  have hjInt:∀j∈T.F.I i,Integrable (fun q=>∑m∈J,e j m q) μ:=fun j hj=>integrable_finsetSum J (fun m hm=>hInt j hj m hm)
  have h:=integral_mono_ae (integrable_finsetSum (T.F.I i) hjInt) (integrable_const _) hAll
  rw [integral_finsetSum (T.F.I i) hjInt,integral_const,smul_eq_mul] at h
  have he:(∑j∈T.F.I i,∫q,∑m∈J,e j m q∂μ)=∑j∈T.F.I i,∑m∈J,∫q,e j m q∂μ:=by
    apply sum_congr rfl
    intro j hj
    rw [integral_finsetSum J (fun m hm=>hInt j hj m hm)]
  rw [he] at h
  change (∑j∈T.F.I i,∑m∈J,∫q,e j m q∂μ)≤64*D^2*W*(Q.σ i)^2
  convert h using 1 <;> dsimp [W,μ] <;> ring

end YauGap.Rotation
