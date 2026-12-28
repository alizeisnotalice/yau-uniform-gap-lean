module

public import YauGap.Normalization.UnmaskedSurface

@[expose] public noncomputable section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology ENNReal
open Filter MeasureTheory Set

namespace YauGap.Normalization

open Intrinsic Resolvent

variable {n : ℕ}

/-- Separate physical probability parameter s from the graph normal resolvent
parameter t. In the area-probability convention, t=s*area M. -/
theorem exists_selected_surface_lowMean_graphParameter
    (hn : 0 < n) (M : ℕ → Set (E (n+2))) (hM : ∀ i, Hypersurface (M i))
    (s : ℕ → ℝ) (hs : ∀ i, 0 < s i)
    (t : ℕ → ℝ) (ht : ∀ i, 0 < t i)
    (u r : ℕ → E (n+2) → ℝ) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hr : ∀ i, Continuous (r i)) (hLap : ∀ i, Green.IsLaplacian (M i) (u i)
      (fun x => -(r i x+(n:ℝ)/2*u i x)))
    (h₂ : ∀ i, (∫ x, (u i x)^2 ∂areaProbability (M i)) = 1)
    {E₀ : ℝ} (hE : 0 ≤ E₀) (hEbd : ∀ i, dirichletEnergy (M i) (u i)/area (M i) ≤ E₀)
    (hres : Tendsto (fun i => Real.sqrt (surfaceMass (M i) (r i)/area (M i))) atTop (𝓝 0))
    (hmean : Tendsto (fun i => ∫ x, |u i x| ∂areaProbability (M i)) atTop (𝓝 0))
    (hnormal : Tendsto (fun i => Real.sqrt (reflectionMass (hM i) (t i) (u i) (hu i).continuous))
      atTop (𝓝 0))
    (htail : ∀ δ > 0, Tendsto (fun i => scaledSquaredTail (areaProbability (M i)) (u i) (s i) δ)
      atTop (𝓝 0)) :
    ∃ (k L : ℕ → ℕ) (j : ℕ → ℤ) (ε : ℕ → ℝ) (hL : ∀ i, 0 < L i),
      StrictMono k ∧ StrictMono L ∧
      let a := fun i => amplitude (j i)
      let q := fun i => amplitudeWeight (areaProbability (M (k i))) (u (k i)) (j i)
      let μ := fun i => selectedMeasure (areaProbability (M (k i))) (a i) (q i)
      let σ := fun i => selectedScale (s (k i)) (a i) (q i)
      let h := fun i x => (ε i/a i)*signedMaskTrace (u (k i)) (L i) (j i) x
      let g := fun i x => ((1:ℝ)/a i)*absMaskTrace (u (k i)) (L i) (j i) x
      (∀ i, 0 < q i ∧ (ε i = 1 ∨ ε i = -1) ∧ 0 < σ i ∧
        1/8 ≤ (μ i).real {x | h i x ∈ Icc (1:ℝ) 2}) ∧
      (∀ i x, g i x = |h i x|) ∧
      Tendsto (fun i => σ i * (2:ℝ)^(5*L i)) atTop (𝓝 0) ∧
      Tendsto σ atTop (𝓝 0) ∧
      Tendsto (fun i => normalizedSurfaceCost (hM (k i)) (t (k i)) (μ i)
        (g := g i) (continuous_const.mul
          (signedMaskTrace_smooth (hu (k i)) (hL i) (j i)).continuous : Continuous (h i))) atTop (𝓝 0) ∧
      (∀ c : ℝ, 0 < c → ∃ Cc : ℝ, 0 < Cc ∧
        ∀ i, (∫ x in {x | c < |h i x|}, |h i x| ^ (3/2:ℝ) ∂μ i) ≤ Cc) := by
  let τ := fun i => areaProbability (M i)
  let : ∀ i, IsProbabilityMeasure (τ i) := fun i => Normal.area_probability (hM i)
  let cost (L i : ℕ) (j : ℤ) : ℝ≥0∞ :=
    if hL : 0 < L then surfaceSelectedCost (hM i) (t i) (hu i) hL j else 0
  obtain ⟨C,hC,hbd⟩ := eventual_surfaceSelectedCost_budget hn M hM t ht u r hu hr hLap h₂ hE hEbd
    hres hmean hnormal
  have hcost (L : ℕ) (hL : 0 < L) : ∀ᶠ i in atTop,
      (∑' j, ENNReal.ofReal (amplitudeWeight (τ i) (u i) j) * cost L i j) ≤
        ENNReal.ofReal (C/(L:ℝ)) := by
    simpa [cost,hL,τ] using hbd L hL
  have hI (i : ℕ) : Integrable (fun x => (u i x)^2) (τ i) :=
    (surface_integrable_of_continuousOn (hM i) ((hu i).continuous.pow 2).continuousOn).smul_measure
      ENNReal.ofReal_ne_top
  obtain ⟨k,L,j,ε,hk,hLm,hL,hsel,hscale,hsig,hCst,hT⟩ :=
    exists_masked_normalization τ u (fun i => (hu i).continuous.measurable) hI h₂ s hs htail cost hC hcost
  let a i := amplitude (j i)
  let q i := amplitudeWeight (τ (k i)) (u (k i)) (j i)
  let μ i := selectedMeasure (τ (k i)) (a i) (q i)
  let σ i := selectedScale (s (k i)) (a i) (q i)
  let f i := fun x => (ε i/a i)*signedMaskTrace (u (k i)) (L i) (j i) x
  let g i := fun x => ((1:ℝ)/a i)*absMaskTrace (u (k i)) (L i) (j i) x
  have hfe (i : ℕ) : f i = scaledValue (u (k i))
      (fun x => logarithmicMask (L i) (j i) (u (k i) x)) (a i) (ε i) := by
    funext x
    simp only [f,signedMaskTrace,scaledValue]
    ring
  refine ⟨k,L,j,ε,hL,hk,hLm, fun i => ?_, fun i x => ?_, hscale,hsig, ?_, ?_⟩
  · change 0 < q i ∧ (ε i = 1 ∨ ε i = -1) ∧ 0 < σ i ∧
        1/8 ≤ (μ i).real {x | f i x ∈ Icc (1:ℝ) 2}
    rw [hfe i]
    exact hsel i
  · exact congrFun (abs_scaled_maskTrace (amplitude_pos (j i)) (hsel i).2.1 (hL i) (j i)).symm x
  · let N (i : ℕ) := normalizedSurfaceCost (hM (k i)) (t (k i)) (μ i) (g := g i)
      (continuous_const.mul (signedMaskTrace_smooth (hu (k i)) (hL i) (j i)).continuous :
        Continuous (f i))
    have hh (i : ℕ) : q i * N i = surfaceMaskCost (hM (k i)) (t (k i)) (hu (k i)) (hL i) (j i) :=
      weighted_normalizedSurfaceCost (hM (k i)) (t (k i)) (hu (k i)) (hL i)
        (j i) (amplitude_pos (j i)) (hsel i).1 (hsel i).2.1
    have hN (i : ℕ) : 0 ≤ N i := by
      have hb := surfaceMaskCost_nonneg (hM (k i)) hn (t (k i)) (hu (k i)) (hL i) (j i)
      rw [← hh] at hb
      exact nonneg_of_mul_nonneg_right hb (hsel i).1
    have hNT : Tendsto (fun i => ENNReal.ofReal (N i)) atTop (𝓝 0) := by
      refine hCst.congr (fun i => ?_)
      dsimp only [cost]
      rw [dif_pos (hL i)]
      unfold surfaceSelectedCost
      dsimp only
      rw [if_pos (hsel i).1]
      congr 1
      rw [← hh, mul_div_cancel_left₀ _ (show q i ≠ 0 from (hsel i).1.ne')]
    have hNT' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hNT
    rw [ENNReal.toReal_zero] at hNT'
    exact hNT'.congr (fun i => ENNReal.toReal_ofReal (hN i))
  · intro c hc
    obtain ⟨Cc,hCc,hbound⟩ := hT c hc
    refine ⟨Cc,hCc,fun i => ?_⟩
    change (∫ x in {x | c < |f i x|}, |f i x| ^ (3/2:ℝ) ∂μ i) ≤ Cc
    rw [hfe i]
    exact hbound i


/-- Unmasked branch with the same explicit separation of parameters. -/
theorem exists_selected_surface_unmasked_graphParameter
    (hn : 0 < n) (M : ℕ → Set (E (n+2))) (hM : ∀ i, Hypersurface (M i))
    (s : ℕ → ℝ) (hs : ∀ i, 0 < s i) (hs₀ : Tendsto s atTop (𝓝 0))
    (t : ℕ → ℝ) (ht : ∀ i, 0 < t i)
    (u : ℕ → E (n+2) → ℝ) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (h₂ : ∀ i, (∫ x, (u i x)^2 ∂areaProbability (M i)) = 1)
    (hmean : ∀ i, (∫ x, u i x ∂areaProbability (M i)) = 0)
    (hdef : Tendsto (fun i => centeredIntrinsicDefect (M i) (areaProbability (M i))
      ((n:ℝ)/2) (u i)) atTop (𝓝 0))
    (hnormal : Tendsto (fun i => reflectionMass (hM i) (t i) (u i) (hu i).continuous)
      atTop (𝓝 0))
    {d : ℝ} (hd : 0 < d) (hfreq : ∃ᶠ i in atTop, d ≤ ∫ x, |u i x| ∂areaProbability (M i)) :
    ∃ (k : ℕ → ℕ) (j : ℤ) (q₀ : ℝ) (ε : ℕ → ℝ), StrictMono k ∧ 0 < q₀ ∧
      let a := amplitude j
      let q := fun i => amplitudeWeight (areaProbability (M (k i))) (u (k i)) j
      let μ := fun i => selectedMeasure (areaProbability (M (k i))) a (q i)
      let σ := fun i => selectedScale (s (k i)) a (q i)
      let h := fun i x => (ε i/a)*u (k i) x
      (∀ i, q₀ ≤ q i ∧ (ε i = 1 ∨ ε i = -1) ∧ 0 < σ i ∧
        1/8 ≤ (μ i).real {x | h i x ∈ Icc (1:ℝ) 2}) ∧
      Tendsto σ atTop (𝓝 0) ∧
      (∀ i, (∫ x, h i x ∂μ i) = 0 ∧ (∫ x, (h i x)^2 ∂μ i) = 1/q i) ∧
      Tendsto (fun i => centeredIntrinsicDefect (M (k i)) (μ i) ((n:ℝ)/2) (h i)) atTop (𝓝 0) ∧
      Tendsto (fun i => (μ i).real univ * reflectionMass (hM (k i)) (t (k i)) (h i)
        (continuous_const.mul (hu (k i)).continuous : Continuous (h i))) atTop (𝓝 0) ∧
      (∀ c : ℝ, 0 < c → ∀ i, (∫ x in {x | c < |h i x|}, |h i x| ^ (3/2:ℝ) ∂μ i) ≤
        c ^ (-1/2:ℝ) / q₀) := by
  let τ := fun i => areaProbability (M i)
  let : ∀ i, IsProbabilityMeasure (τ i) := fun i => Normal.area_probability (hM i)
  have hI (i : ℕ) : Integrable (fun x => |u i x|) (τ i) :=
    (surface_integrable_of_continuousOn (hM i) (hu i).continuous.abs.continuousOn).smul_measure
      ENNReal.ofReal_ne_top
  have hI₂ (i : ℕ) : Integrable (fun x => (u i x)^2) (τ i) :=
    (surface_integrable_of_continuousOn (hM i) ((hu i).continuous.pow 2).continuousOn).smul_measure
      ENNReal.ofReal_ne_top
  obtain ⟨k,j,q₀,ε,hk,hq₀,hsel,hσ,hMass,hTail⟩ :=
    exists_unmasked_normalization τ u (fun i => (hu i).continuous.measurable) hI hI₂ h₂
      hmean s hs hs₀ hd hfreq
  let a := amplitude j
  let q i := amplitudeWeight (τ (k i)) (u (k i)) j
  let μ i := selectedMeasure (τ (k i)) a (q i)
  let σ i := selectedScale (s (k i)) a (q i)
  let h i := fun x => (ε i/a)*u (k i) x
  have hq (i : ℕ) : 0 < q i := hq₀.trans_le (hsel i).1
  have hε (i : ℕ) : (ε i)^2 = 1 := by
    rcases (hsel i).2.1 with he | he <;> rw [he] <;> norm_num
  have hval (i : ℕ) : h i = scaledValue (u (k i)) (fun _ => 1) a (ε i) := by
    funext x
    simp only [h,scaledValue,mul_one]
    ring
  refine ⟨k,j,q₀,ε,hk,hq₀,fun i => ?_, hσ,fun i => ?_, ?_, ?_, fun c hc i => ?_⟩
  · change q₀ ≤ q i ∧ (ε i = 1 ∨ ε i = -1) ∧ 0 < σ i ∧
        1/8 ≤ (μ i).real {x | h i x ∈ Icc (1:ℝ) 2}
    rw [hval]
    exact hsel i
  · change (∫ x, h i x ∂μ i) = 0 ∧ (∫ x, (h i x)^2 ∂μ i) = 1/q i
    rw [hval]
    exact hMass i
  · let V i := centeredIntrinsicDefect (M (k i)) (μ i) ((n:ℝ)/2) (h i)
    have hh (i : ℕ) : q i * V i =
        centeredIntrinsicDefect (M (k i)) (τ (k i)) ((n:ℝ)/2) (u (k i)) :=
      weighted_centeredIntrinsicDefect (hM (k i)) (hu (k i)) _ (amplitude_pos j) (hq i) (hε i)
    have hVp (i : ℕ) : 0 ≤ V i := by
      have he := centeredIntrinsicDefect_areaProbability_nonneg (hM (k i)) hn (hu (k i))
      rw [← hh] at he
      exact nonneg_of_mul_nonneg_right he (hq i)
    have hb (i : ℕ) : V i ≤ centeredIntrinsicDefect (M (k i)) (τ (k i)) ((n:ℝ)/2) (u (k i))/q₀ := by
      apply (le_div_iff₀ hq₀).mpr
      rw [← hh, mul_comm (V i) q₀]
      exact mul_le_mul_of_nonneg_right (hsel i).1 (hVp i)
    have hlim := (hdef.comp hk.tendsto_atTop).div_const q₀
    rw [zero_div] at hlim
    exact squeeze_zero hVp hb hlim
  · let V i := (μ i).real univ * reflectionMass (hM (k i)) (t (k i)) (h i)
      (continuous_const.mul (hu (k i)).continuous : Continuous (h i))
    have hh (i : ℕ) : q i * V i = reflectionMass (hM (k i)) (t (k i)) (u (k i)) (hu (k i)).continuous := by
      dsimp only [V]
      rw [← mul_assoc]
      exact weighted_reflectionMass _ _ _ (amplitude_pos j) (hq i) (hε i)
    have hVp (i : ℕ) : 0 ≤ V i := by
      have he := reflectionMass_nonneg (hM (k i)) (t (k i)) (hu (k i)).continuous
      rw [← hh] at he
      exact nonneg_of_mul_nonneg_right he (hq i)
    have hb (i : ℕ) : V i ≤ reflectionMass (hM (k i)) (t (k i)) (u (k i)) (hu (k i)).continuous/q₀ := by
      apply (le_div_iff₀ hq₀).mpr
      rw [← hh, mul_comm (V i) q₀]
      exact mul_le_mul_of_nonneg_right (hsel i).1 (hVp i)
    have hlim := (hnormal.comp hk.tendsto_atTop).div_const q₀
    rw [zero_div] at hlim
    exact squeeze_zero hVp hb hlim
  · change (∫ x in {x | c < |h i x|}, |h i x| ^ (3/2:ℝ) ∂μ i) ≤ _
    rw [hval]
    exact hTail c hc i


/-- The actual unnormalized resolvent parameter is unchanged under the
selected measure scaling. The area measure is μ=(a²/q)/area M times dA. -/
theorem selectedScale_areaFactor_ratio {M : Set (E (n+2))} (hM : Hypersurface M) {s a q : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hq : 0 < q) :
    selectedScale s a q / ((a^2/q)/area M) = s*area M := by
  unfold selectedScale
  field_simp [ha.ne',hq.ne',(area_pos hM).ne']

end YauGap.Normalization
