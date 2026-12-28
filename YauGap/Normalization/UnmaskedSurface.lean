module

public import YauGap.Normalization.SelectedSurface
public import YauGap.Normalization.Unmasked

@[expose] public noncomputable section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology ENNReal
open Filter MeasureTheory Set

namespace YauGap.Normalization

open Intrinsic Resolvent

variable {n : ℕ}

/-- The concrete unmasked branch of the normalization. The fixed amplitude
and uniformly positive bin weight preserve the intrinsic and normal limits. -/
theorem exists_selected_surface_unmasked
    (hn : 0 < n) (M : ℕ → Set (E (n+2))) (hM : ∀ i, Hypersurface (M i))
    (s : ℕ → ℝ) (hs : ∀ i, 0 < s i) (hs₀ : Tendsto s atTop (𝓝 0))
    (u : ℕ → E (n+2) → ℝ) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (h₂ : ∀ i, (∫ x, (u i x)^2 ∂areaProbability (M i)) = 1)
    (hmean : ∀ i, (∫ x, u i x ∂areaProbability (M i)) = 0)
    (hdef : Tendsto (fun i => centeredIntrinsicDefect (M i) (areaProbability (M i))
      ((n:ℝ)/2) (u i)) atTop (𝓝 0))
    (hnormal : Tendsto (fun i => reflectionMass (hM i) (s i) (u i) (hu i).continuous)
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
      Tendsto (fun i => (μ i).real univ * reflectionMass (hM (k i)) (s (k i)) (h i)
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
  · let V i := (μ i).real univ * reflectionMass (hM (k i)) (s (k i)) (h i)
      (continuous_const.mul (hu (k i)).continuous : Continuous (h i))
    have hh (i : ℕ) : q i * V i = reflectionMass (hM (k i)) (s (k i)) (u (k i)) (hu (k i)).continuous := by
      dsimp only [V]
      rw [← mul_assoc]
      exact weighted_reflectionMass _ _ _ (amplitude_pos j) (hq i) (hε i)
    have hVp (i : ℕ) : 0 ≤ V i := by
      have he := reflectionMass_nonneg (hM (k i)) (s (k i)) (hu (k i)).continuous
      rw [← hh] at he
      exact nonneg_of_mul_nonneg_right he (hq i)
    have hb (i : ℕ) : V i ≤ reflectionMass (hM (k i)) (s (k i)) (u (k i)) (hu (k i)).continuous/q₀ := by
      apply (le_div_iff₀ hq₀).mpr
      rw [← hh, mul_comm (V i) q₀]
      exact mul_le_mul_of_nonneg_right (hsel i).1 (hVp i)
    have hlim := (hnormal.comp hk.tendsto_atTop).div_const q₀
    rw [zero_div] at hlim
    exact squeeze_zero hVp hb hlim
  · change (∫ x in {x | c < |h i x|}, |h i x| ^ (3/2:ℝ) ∂μ i) ≤ _
    rw [hval]
    exact hTail c hc i

end YauGap.Normalization
