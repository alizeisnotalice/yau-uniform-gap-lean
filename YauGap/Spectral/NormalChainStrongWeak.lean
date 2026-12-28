module

public import YauGap.Spectral.NormalChainPhysicalBudget
public import YauGap.Spectral.NormalChainSphereRellich

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit

namespace YauGap.Spectral

variable {X G : Type*} [MeasurableSpace X] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Strong times weak convergence in actual Hilbert L², with bounded
norms of the weak sequence. -/
theorem normal_chain_strong_weak_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f g : ℕ→H) (F G : H) (K : ℝ) (hK : 0≤K)
    (hf : Tendsto f atTop (𝓝 F)) (hg : ∀ z : H,Tendsto (fun i=>⟪g i,z⟫_ℝ) atTop (𝓝 ⟪G,z⟫_ℝ))
    (hBound : ∀ i,‖g i‖≤K) :
    Tendsto (fun i=>⟪g i,f i⟫_ℝ) atTop (𝓝 ⟪G,F⟫_ℝ) := by
  have hErr : Tendsto (fun i=>⟪g i,f i-F⟫_ℝ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (hf.sub_const F).norm
    have hLim : Tendsto (fun i=>K*‖f i-F‖) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero,mul_zero] using (tendsto_const_nhds (x := K)).mul h
    refine squeeze_zero (fun _=>norm_nonneg _) (fun i=>?_ ) hLim
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hBound i) (norm_nonneg _))
  have h := hErr.add (hg F)
  simpa only [inner_sub_right,sub_add_cancel,zero_add] using h

/-- Multiplication of a scalar L² function by an actually bounded
measurable field defines a Lipschitz L² vector-valued operator. -/
theorem normal_chain_strong_weak_product (μ : Measure X)
    (f : ℕ→Lp ℝ 2 μ) (F : Lp ℝ 2 μ) (g : ℕ→Lp G 2 μ) (G₀ : Lp G 2 μ)
    (Y : X→G) (hY : AEStronglyMeasurable Y μ) (C K : ℝ) (hC : 0≤C) (hK : 0≤K)
    (hYC : ∀ᵐ x ∂μ,‖Y x‖≤C)
    (hf : Tendsto f atTop (𝓝 F))
    (hg : ∀ z : Lp G 2 μ,Tendsto (fun i=>⟪g i,z⟫_ℝ) atTop (𝓝 ⟪G₀,z⟫_ℝ))
    (hBound : ∀ i,‖g i‖≤K) :
    Tendsto (fun i=>∫ y,f i y * ⟪g i y,Y y⟫_ℝ ∂μ) atTop (𝓝 (∫ y,F y*⟪G₀ y,Y y⟫_ℝ ∂μ)) := by
  have hTop : MemLp Y ∞ μ := memLp_top_of_bound hY C hYC
  have hLp (h : Lp ℝ 2 μ) : MemLp (fun x=>h x • Y x) 2 μ := (Lp.memLp h).smul hTop
  let A (h : Lp ℝ 2 μ) := (hLp h).toLp _
  have hAE (h : Lp ℝ 2 μ) : A h =ᵐ[μ] fun x=>h x • Y x := (hLp h).coeFn_toLp
  have hDiff (u v : Lp ℝ 2 μ) : ‖A u-A v‖≤C*‖u-v‖ := by
    have he : (A u-A v : Lp G 2 μ) =ᵐ[μ] fun x=>(u x-v x) • Y x := by
      filter_upwards [Lp.coeFn_sub (A u) (A v),hAE u,hAE v] with x hx hu hv
      rw [hx,Pi.sub_apply,hu,hv,sub_smul]
    have hE : ‖A u-A v‖^2 = ∫ x,‖(u x-v x) • Y x‖^2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      exact integral_congr_ae (he.mono fun x hx=>by
        change ⟪(A u-A v) x,(A u-A v) x⟫_ℝ=_
        rw [hx,real_inner_self_eq_norm_sq])
    have huv : MemLp (fun x=>u x-v x) 2 μ := (Lp.memLp u).sub (Lp.memLp v)
    have hUV : ‖u-v‖^2=∫ x,(u x-v x)^2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub u v] with x hx
      change ⟪(u-v) x,(u-v) x⟫_ℝ=_
      rw [hx,Pi.sub_apply,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
    have hML : MemLp (fun x=>(u x-v x) • Y x) 2 μ := huv.smul hTop
    have hI : Integrable (fun x=>‖(u x-v x) • Y x‖^2) μ :=
      (memLp_two_iff_integrable_sq_norm hML.aestronglyMeasurable).mp hML
    have hLe : (∫ x,‖(u x-v x) • Y x‖^2 ∂μ) ≤ C^2*(∫ x,(u x-v x)^2 ∂μ) := by
      rw [← integral_const_mul]
      apply integral_mono_ae hI (huv.integrable_sq.const_mul _)
      filter_upwards [hYC] with x hx
      change ‖(u x-v x) • Y x‖^2 ≤ C^2*(u x-v x)^2
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_comm (C^2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)
    have hn := hE ▸ hLe
    rw [← hUV,← mul_pow] at hn
    nlinarith only [hn,norm_nonneg (A u-A v),show 0≤C*‖u-v‖ by positivity]
  have hA : Tendsto (fun i=>A (f i)) atTop (𝓝 (A F)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hF := tendsto_iff_dist_tendsto_zero.mp hf
    have H := (tendsto_const_nhds (x:=C)).mul hF
    simp only [mul_zero] at H
    refine squeeze_zero (fun _=>dist_nonneg) (fun i=>?_ ) H
    simp only [dist_eq_norm]
    exact hDiff _ _
  have h := normal_chain_strong_weak_inner (fun i=>A (f i)) g (A F) G₀ K hK hA hg hBound
  have he (p : Lp ℝ 2 μ) (q : Lp G 2 μ) :
      ⟪q,A p⟫_ℝ=∫ y,p y*⟪q y,Y y⟫_ℝ ∂μ := by
    rw [L2.inner_def]
    exact integral_congr_ae ((hAE p).mono fun y hy=>by
      change ⟪q y,A p y⟫_ℝ=_
      rw [hy,real_inner_smul_right])
  simpa only [he] using h

/-- Weak H¹ convergence of true centered jets implies weak L²
convergence of their actual gradient via the Hilbert adjoint. -/
theorem normal_chain_weak_gradient {n : ℕ} (p : ℕ→sphereMeanZeroSpace n) (P : sphereMeanZeroSpace n)
    (hWeak : ∀ z : sphereMeanZeroSpace n,Tendsto (fun i=>⟪p i,z⟫_ℝ) atTop (𝓝 ⟪P,z⟫_ℝ)) :
    ∀ z : Lp (E (n+2)) 2 (sideMeasure (unitSphere n)),
      Tendsto (fun i=>⟪sideGradientL2 (unitSphere n) (p i).val,z⟫_ℝ) atTop
        (𝓝 ⟪sideGradientL2 (unitSphere n) P.val,z⟫_ℝ) := by
  let A := (sideGradientL2 (unitSphere n)).comp (sphereMeanZeroSpace n).subtypeL
  intro z
  have h := hWeak (A.adjoint z)
  change Tendsto (fun i=>⟪A (p i),z⟫_ℝ) atTop (𝓝 ⟪A P,z⟫_ℝ)
  simpa only [← ContinuousLinearMap.adjoint_inner_right] using h

end YauGap.Spectral
