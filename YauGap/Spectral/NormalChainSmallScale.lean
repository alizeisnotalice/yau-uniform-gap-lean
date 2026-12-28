module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YauGap.Spectral

variable {S : Type*} [MeasurableSpace S]

/-- The two trace estimates in the selection argument imply decay of the
scale and of the weighted high-value set. The filtered traces may depend
arbitrarily on the moving measure, subject to the actual L² error. -/
theorem normal_chain_small_scale_from_traces (τ : ℕ → Measure S) (s : ℕ → ℝ)
    (hS : ∀ i, 0 ≤ s i) (u v : ℕ → S → ℝ)
    (hu : ∀ i, Measurable (u i)) (hv : ∀ i, Measurable (v i))
    (hUnit : ∀ i, (∫⁻ x, ENNReal.ofReal ((u i x)^2) ∂τ i) = 1)
    (hErr : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal ((v i x-u i x)^2) ∂τ i) atTop (𝓝 0))
    (hScaled : Tendsto (fun i => ENNReal.ofReal (s i) *
      ∫⁻ x, ENNReal.ofReal ((v i x)^2) ∂τ i) atTop (𝓝 0))
    (hWeighted : Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (s i * (v i x)^2 * (u i x)^2) ∂τ i)
      atTop (𝓝 0)) :
    Tendsto s atTop (𝓝 0) ∧ ∀ δ > 0, Tendsto (fun i =>
      ∫⁻ x in {x | δ < Real.sqrt (s i) * |u i x|}, ENNReal.ofReal ((u i x)^2) ∂τ i) atTop (𝓝 0) := by
  let a (i : ℕ) (x : S) := ENNReal.ofReal ((v i x-u i x)^2)
  let b (i : ℕ) (x : S) := ENNReal.ofReal ((v i x)^2)
  let q (i : ℕ) (x : S) := ENNReal.ofReal ((u i x)^2)
  let w (i : ℕ) (x : S) := ENNReal.ofReal (s i * (v i x)^2 * (u i x)^2)
  have hAm (i : ℕ) : Measurable (a i) := (((hv i).sub (hu i)).pow_const (2 : ℕ)).ennreal_ofReal
  have hBm (i : ℕ) : Measurable (b i) := ((hv i).pow_const (2 : ℕ)).ennreal_ofReal
  have hWm (i : ℕ) : Measurable (w i) :=
    ((((hv i).pow_const (2 : ℕ)).const_mul (s i)).mul ((hu i).pow_const (2 : ℕ))).ennreal_ofReal
  have hSum (i : ℕ) : (1 : ℝ≥0∞) ≤ 2 * (∫⁻ x, a i x ∂τ i) + 2 * (∫⁻ x, b i x ∂τ i) := by
    rw [← hUnit i, ← lintegral_const_mul _ (hAm i), ← lintegral_const_mul _ (hBm i),
      ← lintegral_add_left ((hAm i).const_mul _)]
    apply lintegral_mono
    intro x
    dsimp only [a, b]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [sq_nonneg (2 * v i x - u i x)]
  have hLower : ∀ᶠ i in atTop, ENNReal.ofReal (1 / 4) ≤ ∫⁻ x, b i x ∂τ i := by
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hErr (ENNReal.ofReal (1/4))
      (ENNReal.ofReal_pos.mpr (by norm_num))] with i hi
    by_contra hSmall
    have hA : 2 * (∫⁻ x, a i x ∂τ i) ≤ 1 / 2 :=
      (mul_le_mul_right hi 2).trans_eq (by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
        simpa only [one_div, ENNReal.ofReal_ofNat] using ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2))
    have hB : 2 * (∫⁻ x, b i x ∂τ i) < 1 / 2 :=
      (ENNReal.mul_lt_mul_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
        (lt_of_not_ge hSmall)).trans_eq (by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
          simpa only [one_div, ENNReal.ofReal_ofNat] using ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2))
    exact (not_lt_of_ge (hSum i)) ((ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top (by simp) hA) hA hB).trans_eq
      (ENNReal.add_halves 1))
  refine ⟨?_, ?_⟩
  · have hOf : Tendsto (fun i => ENNReal.ofReal (s i)) atTop (𝓝 0) := by
      have hT : Tendsto (fun i => 4 * (ENNReal.ofReal (s i) * ∫⁻ x, b i x ∂τ i)) atTop (𝓝 0) := by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := 4) hScaled (Or.inr (by simp))
      refine ENNReal.tendsto_nhds_zero.mpr (fun ε hε => ?_)
      filter_upwards [hLower, ENNReal.tendsto_nhds_zero.mp hT ε hε] with i hL hT
      have hC : (4 : ℝ≥0∞) * ENNReal.ofReal (1/4) = 1 := by
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ))]
        norm_num
      calc
        _ = 4 * (ENNReal.ofReal (s i) * ENNReal.ofReal (1/4)) := by
          rw [mul_left_comm, hC, mul_one]
        _ ≤ _ := (mul_le_mul_right (mul_le_mul_right hL _) _).trans hT
    have hReal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hOf
    simpa only [Function.comp_def, ENNReal.toReal_zero, ENNReal.toReal_ofReal, hS] using hReal
  · intro δ hδ
    let C := ENNReal.ofReal (4/δ^2)
    let A (i : ℕ) := {x | δ < Real.sqrt (s i) * |u i x|}
    have hA (i : ℕ) : MeasurableSet (A i) :=
      measurableSet_lt measurable_const ((continuous_abs.measurable.comp (hu i)).const_mul _)
    have hPoint (i : ℕ) (x : S) (hx : x ∈ A i) :
        q i x ≤ 4 * a i x + C * w i x := by
      by_cases hh : |v i x - u i x| ≤ |u i x| / 2
      · have hU : |u i x| ≤ 2 * |v i x| := by
          have ht := abs_sub_abs_le_abs_sub (u i x) (v i x)
          rw [abs_sub_comm (u i x) (v i x)] at ht
          linarith
        have hx' : δ < Real.sqrt (s i) * |u i x| := hx
        have hMul := mul_le_mul_of_nonneg_left hU (Real.sqrt_nonneg (s i))
        have hSq := pow_lt_pow_left₀ (hx'.trans_le hMul) hδ.le (by decide : (2 : ℕ) ≠ 0)
        have hSq' : δ^2 ≤ 4 * (s i * (v i x)^2) := by
          simp only [mul_pow, sq_abs, Real.sq_sqrt (hS i)] at hSq
          nlinarith only [hSq]
        have hVal : 1 ≤ (4/δ^2) * (s i * (v i x)^2) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδ), one_mul]
          exact hSq'
        apply le_trans _ (le_add_of_nonneg_left zero_le)
        dsimp only [q, C, w]
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        simpa only [one_mul, mul_assoc] using (mul_le_mul_of_nonneg_right hVal (sq_nonneg (u i x)))
      · have hAbs : |u i x| ≤ 2 * |v i x-u i x| := by linarith [lt_of_not_ge hh]
        have hSq := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
        apply le_trans _ (le_add_of_nonneg_right zero_le)
        dsimp only [q, a]
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        simpa only [q, mul_pow, sq_abs, show (2 : ℝ)^2 = 4 by norm_num] using hSq
    have hIntegral (i : ℕ) : (∫⁻ x in A i, q i x ∂τ i) ≤
        4 * (∫⁻ x, a i x ∂τ i) + C * (∫⁻ x, w i x ∂τ i) := by
      calc
        _ ≤ ∫⁻ x in A i, (4 * a i x + C * w i x) ∂τ i :=
          setLIntegral_mono' (hA i) (hPoint i)
        _ ≤ ∫⁻ x, (4 * a i x + C * w i x) ∂τ i :=
          lintegral_mono' Measure.restrict_le_self le_rfl
        _ = _ := by rw [lintegral_add_left ((hAm i).const_mul _),
          lintegral_const_mul _ (hAm i), lintegral_const_mul _ (hWm i)]
    have hZ : Tendsto (fun i => 4 * (∫⁻ x, a i x ∂τ i) + C * (∫⁻ x, w i x ∂τ i)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (ENNReal.Tendsto.const_mul (a := 4) hErr (Or.inr (by simp))).add
          (ENNReal.Tendsto.const_mul (a := C) hWeighted (Or.inr ENNReal.ofReal_ne_top))
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hZ ε hε] with i hi
    exact (hIntegral i).trans hi

end YauGap.Spectral
