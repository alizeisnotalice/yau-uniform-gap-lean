module

public import YauGap.Normalization.SurfaceSelection

@[expose] public noncomputable section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology ENNReal
open Filter MeasureTheory Set

namespace YauGap.Normalization

open Intrinsic Resolvent

variable {n : ℕ} {M : Set (E (n+2))}

/-- Intrinsic and normal costs in the selected measure. Both the signed
and absolute trace use the actual mask. The effective normal operator
remains unchanged under simultaneous area and parameter scaling. -/
def normalizedSurfaceCost (hM : Hypersurface M) (s : ℝ) (μ : Measure (E (n+2)))
    {f g : E (n+2) → ℝ} (hf : Continuous f) : ℝ :=
  centeredIntrinsicDefect M μ ((n:ℝ)/2) f +
    centeredIntrinsicDefect M μ ((n:ℝ)/2) g +
    (meanConstantMass μ f + meanConstantMass μ g) +
    μ.real univ * reflectionMass hM s f hf

theorem weighted_normalizedSurfaceCost (hM : Hypersurface M) (s : ℝ)
    {u : E (n+2) → ℝ} (hu : ContDiff ℝ ∞ u) {L : ℕ} (hL : 0 < L)
    (j : ℤ) {a q ε : ℝ} (ha : 0 < a) (hq : 0 < q) (hε : ε = 1 ∨ ε = -1) :
    let μ := selectedMeasure (areaProbability M) a q
    let f := fun x => (ε/a)*signedMaskTrace u L j x
    let g := fun x => ((1:ℝ)/a)*absMaskTrace u L j x
    q * normalizedSurfaceCost hM s μ (g := g)
      (continuous_const.mul (signedMaskTrace_smooth hu hL j).continuous : Continuous f) =
      surfaceMaskCost hM s hu hL j := by
  dsimp only
  have hεsq : ε^2 = 1 := by rcases hε with hh | hh <;> rw [hh] <;> norm_num
  unfold normalizedSurfaceCost surfaceMaskCost
  simp only [mul_add, ← mul_assoc]
  change q * centeredIntrinsicDefect M (selectedMeasure (areaProbability M) a q) _
      (fun x => (ε/a)*signedMaskTrace u L j x) +
    q * centeredIntrinsicDefect M (selectedMeasure (areaProbability M) a q) _
      (fun x => ((1:ℝ)/a)*absMaskTrace u L j x) +
    (q * meanConstantMass (selectedMeasure (areaProbability M) a q)
      (fun x => (ε/a)*signedMaskTrace u L j x) +
     q * meanConstantMass (selectedMeasure (areaProbability M) a q)
      (fun x => ((1:ℝ)/a)*absMaskTrace u L j x)) + _ = _
  rw [weighted_centeredIntrinsicDefect hM (signedMaskTrace_smooth hu hL j) _ ha hq hεsq,
    weighted_centeredIntrinsicDefect hM (absMaskTrace_smooth hu hL j) _ ha hq (by norm_num : (1:ℝ)^2=1),
    weighted_meanConstantMass hM _ ha hq hεsq,
    weighted_meanConstantMass hM _ ha hq (by norm_num : (1:ℝ)^2=1)]
  have hR : q * (selectedMeasure (areaProbability M) a q).real univ *
      reflectionMass hM s ((fun _ : E (n+2) => ε/a) * signedMaskTrace u L j)
        (continuous_const.mul (signedMaskTrace_smooth hu hL j).continuous) =
        reflectionMass hM s (signedMaskTrace u L j) (signedMaskTrace_smooth hu hL j).continuous :=
    weighted_reflectionMass hM s (signedMaskTrace_smooth hu hL j).continuous ha hq hεsq
  rw [hR]
  let : IsProbabilityMeasure (areaProbability M) := Normal.area_probability hM
  rw [meanConstantMass_prob,meanConstantMass_prob]

theorem abs_scaled_maskTrace {u : E (n+2) → ℝ} {a ε : ℝ} (ha : 0 < a)
    (hε : ε = 1 ∨ ε = -1) {L : ℕ} (hL : 0 < L) (j : ℤ) :
    (fun x => |(ε/a)*signedMaskTrace u L j x|) =
      fun x => ((1:ℝ)/a)*absMaskTrace u L j x := by
  have hεa : |ε|=1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  funext x
  simp only [signedMaskTrace,absMaskTrace,abs_mul,abs_div,hεa,abs_of_pos ha,
    abs_of_nonneg (logarithmicMask_range (L := L) j (u x)).1]


/-- Actual selected surface sequence in the low-L¹ branch of Section 3.1.
The input residual budgets refer to the concrete intrinsic and normal operators;
the output also carries all countable tail bounds. -/
theorem exists_selected_surface_lowMean
    (hn : 0 < n) (M : ℕ → Set (E (n+2))) (hM : ∀ i, Hypersurface (M i))
    (s : ℕ → ℝ) (hs : ∀ i, 0 < s i)
    (u r : ℕ → E (n+2) → ℝ) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hr : ∀ i, Continuous (r i)) (hLap : ∀ i, Green.IsLaplacian (M i) (u i)
      (fun x => -(r i x+(n:ℝ)/2*u i x)))
    (h₂ : ∀ i, (∫ x, (u i x)^2 ∂areaProbability (M i)) = 1)
    {E₀ : ℝ} (hE : 0 ≤ E₀) (hEbd : ∀ i, dirichletEnergy (M i) (u i)/area (M i) ≤ E₀)
    (hres : Tendsto (fun i => Real.sqrt (surfaceMass (M i) (r i)/area (M i))) atTop (𝓝 0))
    (hmean : Tendsto (fun i => ∫ x, |u i x| ∂areaProbability (M i)) atTop (𝓝 0))
    (hnormal : Tendsto (fun i => Real.sqrt (reflectionMass (hM i) (s i) (u i) (hu i).continuous))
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
      Tendsto (fun i => normalizedSurfaceCost (hM (k i)) (s (k i)) (μ i)
        (g := g i) (continuous_const.mul
          (signedMaskTrace_smooth (hu (k i)) (hL i) (j i)).continuous : Continuous (h i))) atTop (𝓝 0) ∧
      (∀ c : ℝ, 0 < c → ∃ Cc : ℝ, 0 < Cc ∧
        ∀ i, (∫ x in {x | c < |h i x|}, |h i x| ^ (3/2:ℝ) ∂μ i) ≤ Cc) := by
  let τ := fun i => areaProbability (M i)
  let : ∀ i, IsProbabilityMeasure (τ i) := fun i => Normal.area_probability (hM i)
  let cost (L i : ℕ) (j : ℤ) : ℝ≥0∞ :=
    if hL : 0 < L then surfaceSelectedCost (hM i) (s i) (hu i) hL j else 0
  obtain ⟨C,hC,hbd⟩ := eventual_surfaceSelectedCost_budget hn M hM s hs u r hu hr hLap h₂ hE hEbd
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
  · let N (i : ℕ) := normalizedSurfaceCost (hM (k i)) (s (k i)) (μ i) (g := g i)
      (continuous_const.mul (signedMaskTrace_smooth (hu (k i)) (hL i) (j i)).continuous :
        Continuous (f i))
    have hh (i : ℕ) : q i * N i = surfaceMaskCost (hM (k i)) (s (k i)) (hu (k i)) (hL i) (j i) :=
      weighted_normalizedSurfaceCost (hM (k i)) (s (k i)) (hu (k i)) (hL i)
        (j i) (amplitude_pos (j i)) (hsel i).1 (hsel i).2.1
    have hN (i : ℕ) : 0 ≤ N i := by
      have hb := surfaceMaskCost_nonneg (hM (k i)) hn (s (k i)) (hu (k i)) (hL i) (j i)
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

end YauGap.Normalization
