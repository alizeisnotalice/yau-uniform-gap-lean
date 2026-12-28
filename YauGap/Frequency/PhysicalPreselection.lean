module

public import YauGap.Frequency.PhysicalPretrace
public import YauGap.Frequency.WeightedBandMeasure
public import YauGap.Frequency.PhysicalPreselectionScalar

/-! # Exact small normal parameter and weighted high-value tail -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology ENNReal InnerProductSpace

namespace YauGap.Frequency

open YauGap.Normal Resolvent Intrinsic Normalization Geometry Harmonic Spectral

variable {n : ℕ}

theorem actual_preselection_small_s_and_tail (hn : 0<n)
    (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (u : ℕ→SmoothPhysicalTrace n) (s : ℕ→ℝ) (hs : ∀i,0<s i)
    (hMass : ∀i,(∫ x,(u i).value x^2∂areaProbability (M i))=1)
    (hcut : ∀ i j,j∉bandIndices (hM i) (3*(n:ℝ)/4)→
      graphCoefficient (hM i) (smoothGraphVector (hM i) (u i).value (u i).smooth) j=0)
    (hDef : Tendsto (fun i=>centeredIntrinsicDefect (M i) (areaProbability (M i))
      ((n:ℝ)/2) (u i).value) atTop (𝓝 0))
    (hRef : Tendsto (fun i=>reflectionMass (hM i) (s i*area (M i))
      (u i).value (u i).smooth.continuous) atTop (𝓝 0)) :
    Tendsto s atTop (𝓝 0) ∧
      ∀ δ>0,Tendsto (fun i=>scaledSquaredTail (areaProbability (M i)) (u i).value (s i) δ) atTop (𝓝 0) := by
  let κ i := (area (M i))⁻¹
  let τ i := areaProbability (M i)
  have hκ (i:ℕ) : 0<κ i:=inv_pos.mpr (area_pos (hM i))
  have hτ (i:ℕ) : τ i=ENNReal.ofReal (κ i)•surfaceMeasure (M i):=rfl
  have hT (i:ℕ) : s i/κ i=s i*area (M i):=by dsimp [κ];field_simp
  have hNorm (i:ℕ) : Real.sqrt (κ i)*‖(u i).vec (hM i)‖≤1 := by
    have h := hMass i
    rw [integral_areaProbability (hM i)] at h
    change surfaceMass (M i) (u i).value/area (M i)=1 at h
    rw [←surfaceL2_norm_sq (hM i) (u i).smooth.continuous] at h
    apply (sq_le_sq₀ (by positivity) (by norm_num : (0:ℝ)≤1)).mp
    rw [mul_pow,Real.sq_sqrt (hκ i).le,one_pow]
    change κ i*‖(u i).vec (hM i)‖^2≤1
    rw [show κ i*‖(u i).vec (hM i)‖^2=‖surfaceL2 (hM i) (u i).value (u i).smooth.continuous‖^2/area (M i) by
      dsimp [κ,SmoothPhysicalTrace.vec];ring]
    exact h.le
  have hD : Tendsto (fun i=>centeredIntrinsicDefect (M i)
      (ENNReal.ofReal (κ i)•surfaceMeasure (M i)) ((n:ℝ)/2) (u i).value) atTop (𝓝 0) := hDef
  have hR : Tendsto (fun i=>(ENNReal.ofReal (κ i)•surfaceMeasure (M i)).real univ*
      reflectionMass (hM i) (s i/κ i) (u i).value (u i).smooth.continuous) atTop (𝓝 0) := by
    apply hRef.congr
    intro i
    rw [hT i,←hτ i]
    let : IsProbabilityMeasure (τ i):=normal_chain_area_probability_one (hM i)
    rw [show (τ i).real univ=1 by simp [measureReal_def],one_mul]
  let q i := filterF (hM i) hn (div_pos (hs i) (hκ i)) (u i)
  let S := BesselTraceSphere (E (n+2))
  let η i := besselTraceAreaProbability (M i)
  let ξ i := lowBandWeightedArea (M i) (u i).value
  let G := Real.exp (1/4+(n:ℝ)^2/2+3*(n:ℝ)/2)
  have hηMass (i:ℕ) : η i univ≤ENNReal.ofReal 1:=by rw [ENNReal.ofReal_one]; exact (bessel_trace_area_probability_mass (hM i)).le
  have hηSupp (i:ℕ) : ∀ᵐ x:S∂η i,x.val∈M i := by
    have h := normal_chain_area_probability_ae (hM i)
    rw [←bessel_trace_map_area_probability (hM i)] at h
    exact ae_of_ae_map measurable_subtypeVal.aemeasurable h
  have hξMass (i:ℕ) : ξ i univ≤ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    exact (lowBandWeightedArea_mass (hM i) (u i).smooth.continuous (hMass i)).le
  have hξSupp (i:ℕ) : ∀ᵐ x:S∂ξ i,x.val∈M i := lowBandWeightedArea_support (hM i)
  have hTrace₁ := normalizedFilterChain_weighted_trace_zero hn M hM u κ s hκ hs
    (K:=1) zero_le_one hNorm hD (shift:=0) (by omega) (by omega)
    η 1 (Real.exp ((n:ℝ)/4)) zero_le_one (Real.exp_nonneg _)
    hηMass (fun i x r hr hr₁=>bessel_trace_area_probability_growth (hM i) x hr hr₁) hηSupp
  have hTrace₂ := normalizedFilterChain_weighted_trace_zero hn M hM u κ s hκ hs
    (K:=1) zero_le_one hNorm hD (shift:=0) (by omega) (by omega)
    ξ 1 G zero_le_one (Real.exp_nonneg _)
    hξMass (fun i x r hr _=>lowBandWeightedArea_growth (hM i) hn (u i).smooth (hcut i) (hMass i) x hr) hξSupp
  have hCast₁ : (((n:ℤ)+8+0).toNat)=n+8:=by omega
  have hCast₂ : (((n:ℤ)+8-0).toNat)=n+8:=by omega
  simp only [hCast₁,hCast₂] at hTrace₁ hTrace₂
  change Tendsto (fun i=>∫⁻ x:S,ENNReal.ofReal ((Real.sqrt (s i)*(q i).value x.val)^2)∂η i) atTop (𝓝 0) at hTrace₁
  change Tendsto (fun i=>∫⁻ x:S,ENNReal.ofReal ((Real.sqrt (s i)*(q i).value x.val)^2)∂ξ i) atTop (𝓝 0) at hTrace₂
  have hA : Tendsto (fun i=>∫⁻ x,ENNReal.ofReal (s i*(q i).value x^2)∂τ i) atTop (𝓝 0) := by
    apply hTrace₁.congr
    intro i
    have hMeas : Measurable (fun x=>ENNReal.ofReal ((Real.sqrt (s i)*(q i).value x)^2)) :=
      ((continuous_const.mul (q i).smooth.continuous).pow 2).measurable.ennreal_ofReal
    rw [show τ i=areaProbability (M i) from rfl,←bessel_trace_map_area_probability (hM i)]
    have hM' : Measurable (fun x=>ENNReal.ofReal (s i*(q i).value x^2)) :=
      (continuous_const.mul ((q i).smooth.continuous.pow 2)).measurable.ennreal_ofReal
    rw [lintegral_map hM' measurable_subtypeVal]
    apply lintegral_congr
    intro x
    congr 1
    rw [mul_pow,Real.sq_sqrt (hs i).le]
  have hW : Tendsto (fun i=>∫⁻ x,ENNReal.ofReal (s i*(q i).value x^2*(u i).value x^2)∂τ i) atTop (𝓝 0) := by
    apply hTrace₂.congr
    intro i
    have hMeas : Measurable (fun x=>ENNReal.ofReal ((Real.sqrt (s i)*(q i).value x)^2)) :=
      ((continuous_const.mul (q i).smooth.continuous).pow 2).measurable.ennreal_ofReal
    rw [show ξ i=lowBandWeightedArea (M i) (u i).value from rfl,
      lowBandWeightedArea_lintegral (hM i) (u i).smooth.continuous.measurable _ hMeas]
    apply lintegral_congr
    intro x
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    rw [mul_pow,Real.sq_sqrt (hs i).le]
    ring
  have hDiff : Tendsto (fun i=>∫ x,((q i).value x-(u i).value x)^2∂τ i) atTop (𝓝 0) := by
    exact physicalFilter_scaled_error_tendsto hn M hM (fun i=>s i/κ i) κ (fun i=>div_pos (hs i) (hκ i))
      (fun i=>(hκ i).le) u (p:=n+8) (a:=n+8) (b:=n+8) (by omega) hR
  have hInt (i:ℕ) {g:E (n+2)→ℝ} (hg:Continuous g) : Integrable g (τ i) :=
    (surface_integrable_of_continuousOn (hM i) hg.continuousOn).smul_measure ENNReal.ofReal_ne_top
  have hDiffL : Tendsto (fun i=>∫⁻ x,ENNReal.ofReal (((q i).value x-(u i).value x)^2)∂τ i) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal hDiff
    rw [ENNReal.ofReal_zero] at h
    apply h.congr
    intro i
    exact ofReal_integral_eq_lintegral_ofReal (hInt i (((q i).smooth.continuous.sub (u i).smooth.continuous).pow 2))
      (ae_of_all _ fun _=>sq_nonneg _)
  have hAReal : Tendsto (fun i=>s i*(∫ x,(q i).value x^2∂τ i)) atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hA
    rw [ENNReal.toReal_zero] at h
    apply h.congr
    intro i
    change (∫⁻ x,ENNReal.ofReal (s i*(q i).value x^2)∂τ i).toReal=_
    have hi : Integrable (fun x=>s i*(q i).value x^2) (τ i):=
      (hInt i ((q i).smooth.continuous.pow 2)).const_mul _
    rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _=>mul_nonneg (hs i).le (sq_nonneg _)),
      integral_const_mul,ENNReal.toReal_ofReal]
    exact mul_nonneg (hs i).le (integral_nonneg fun _=>sq_nonneg _)
  have hLower : ∀ᶠ i in atTop,1/4≤∫ x,(q i).value x^2∂τ i := by
    filter_upwards [hDiff.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/4))] with i hi
    have h : (∫ x,(u i).value x^2∂τ i)≤
        ∫ x,2*((q i).value x^2+((q i).value x-(u i).value x)^2)∂τ i := by
      apply integral_mono (hInt i ((u i).smooth.continuous.pow 2))
        (((hInt i ((q i).smooth.continuous.pow 2)).add
          (hInt i (((q i).smooth.continuous.sub (u i).smooth.continuous).pow 2))).const_mul 2)
      intro x
      change (u i).value x^2≤2*((q i).value x^2+((q i).value x-(u i).value x)^2)
      nlinarith [sq_nonneg (2*(q i).value x-(u i).value x)]
    have hQ : Integrable (fun x=>(q i).value x^2) (τ i):=hInt i ((q i).smooth.continuous.pow 2)
    have hDiffI : Integrable (fun x=>((q i).value x-(u i).value x)^2) (τ i):=
      hInt i (((q i).smooth.continuous.sub (u i).smooth.continuous).pow 2)
    rw [integral_const_mul,integral_add hQ hDiffI] at h
    change (∫ x,(u i).value x^2∂areaProbability (M i))≤_ at h
    rw [hMass i] at h
    linarith
  have hsZero : Tendsto s atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hAReal.const_mul 4) (.of_forall fun i=>(hs i).le)
    filter_upwards [hLower] with i hi
    have h := mul_le_mul_of_nonneg_left hi (hs i).le
    linarith
  exact ⟨hsZero,scaledSquaredTail_filtered_tendsto_zero τ (fun i=>(u i).value) (fun i=>(q i).value)
    (fun i=>(u i).smooth.continuous.measurable) (fun i=>(q i).smooth.continuous.measurable)
    s (fun i=>(hs i).le) hDiffL hW⟩

end YauGap.Frequency
