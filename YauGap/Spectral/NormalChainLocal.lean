module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YauGap.Spectral

variable {X : Type*} [MeasurableSpace X]

/-- Cauchy--Schwarz on the actual measure in the relevant ball. -/
theorem normal_chain_local_cauchy
    (μ : Measure X) (f g : X → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, (f x)^2 ∂μ) * Real.sqrt (∫ x, (g x)^2 ∂μ) := by
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hg
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  have h' : (∫ x, |f x| * |g x| ∂μ) ≤
      Real.sqrt (∫ x, (f x)^2 ∂μ) * Real.sqrt (∫ x, (g x)^2 ∂μ) := by
    simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] using h
  have habs : |∫ x, f x * g x ∂μ| ≤ ∫ x, |f x| * |g x| ∂μ := by
    simpa only [Real.norm_eq_abs, abs_mul] using
      norm_integral_le_integral_norm (μ := μ) (fun x => f x * g x)
  exact habs.trans h'

/-- The bound for the limiting product combines the neighboring powers
(q+1) and (q), with the exact resulting exponent (q+1/2). -/
theorem normal_chain_local_product_growth
    (μ : Measure X) (f g : X → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (q : ℕ) {r K L : ℝ} (hr : 0 < r) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hF : (∫ x, (f x)^2 ∂μ) ≤ K * r^(q + 1))
    (hG : (∫ x, (g x)^2 ∂μ) ≤ L * r^q) :
    (∫ x, |f x * g x| ∂μ) ≤ (Real.sqrt K * Real.sqrt L) * r^((q : ℝ) + 1 / 2) := by
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hg
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  have h' : (∫ x, |f x * g x| ∂μ) ≤
      Real.sqrt (∫ x, (f x)^2 ∂μ) * Real.sqrt (∫ x, (g x)^2 ∂μ) := by
    simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow, abs_mul] using h
  have hPow : Real.sqrt (r^(q + 1)) * Real.sqrt (r^q) = r^((q : ℝ) + 1 / 2) := by
    rw [← Real.sqrt_mul (pow_nonneg hr.le _), ← pow_add, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast r, ← Real.rpow_mul hr.le]
    congr 1
    push_cast
    ring
  calc
    _ ≤ _ := h'
    _ ≤ Real.sqrt (K * r^(q + 1)) * Real.sqrt (L * r^q) :=
      mul_le_mul (Real.sqrt_le_sqrt hF) (Real.sqrt_le_sqrt hG)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul hK, Real.sqrt_mul hL, ← hPow]
      ring

/-- The exact square decomposition with the volume mean on a finite
measure space, to be applied to the ball restriction. -/
theorem normal_chain_mean_square_decomposition
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (hf : MemLp f 2 μ) (A : ℝ)
    (hMean : (∫ x, f x ∂μ) = μ.real Set.univ * A) :
    (∫ x, (f x)^2 ∂μ) =
      (∫ x, (f x - A)^2 ∂μ) + μ.real Set.univ * A^2 := by
  have hSq := hf.integrable_sq
  have hF : Integrable f μ := hf.integrable (by norm_num)
  have hCross : Integrable (fun x => (2 * A) * f x) μ := hF.const_mul _
  have hConst : Integrable (fun _ : X => A^2) μ := integrable_const _
  have heq : (∫ x, (f x - A)^2 ∂μ) =
      ∫ x, (f x)^2 - (2 * A) * f x + A^2 ∂μ := by
    apply integral_congr_ae
    exact ae_of_all _ fun _ => by ring
  have hMinus : Integrable (fun x => (f x)^2 - (2 * A) * f x) μ := hSq.sub hCross
  rw [heq, integral_add hMinus hConst, integral_sub hSq hCross,
    integral_const_mul, integral_const, smul_eq_mul, hMean]
  ring

/-- The difference between two averages is controlled by the oscillation
around one of them on the smaller ball. The measure argument is the
restriction to the smaller ball. -/
theorem normal_chain_mean_difference
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (A B : ℝ)
    (hf : MemLp f 2 μ) (hm : 0 < μ.real Set.univ)
    (hAverage : (∫ x, f x ∂μ) = μ.real Set.univ * B) :
    |B - A| ≤ Real.sqrt ((∫ x, (f x - A)^2 ∂μ) / μ.real Set.univ) := by
  have hfInt : Integrable f μ := hf.integrable (by norm_num)
  have hfA : MemLp (fun x => f x - A) 2 μ := hf.sub (memLp_const A)
  have hOne : MemLp (fun _ : X => (1 : ℝ)) 2 μ := memLp_const 1
  have hC := normal_chain_local_cauchy μ (fun x => f x - A) (fun _ => 1) hfA hOne
  simp only [mul_one, one_pow, integral_const, smul_eq_mul] at hC
  rw [integral_sub hfInt (integrable_const A), integral_const, smul_eq_mul,
    hAverage, ← mul_sub, abs_mul, abs_of_pos hm] at hC
  have hE : 0 ≤ ∫ x, (f x - A)^2 ∂μ := integral_nonneg (fun x => sq_nonneg _)
  have hSq := pow_le_pow_left₀ (mul_nonneg hm.le (abs_nonneg _)) hC 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hE, Real.sq_sqrt hm.le] at hSq
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hm]
  apply (mul_le_mul_iff_of_pos_left hm).mp
  nlinarith only [hSq]

/-- The endpoint dyadic logarithm is small enough for the full adjacent
power gain. This estimate is uniform for all (0<r\le1). -/
theorem normal_chain_logarithm_uniform {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    r * (1 + |Real.log r|)^2 ≤ 4 := by
  let s := Real.sqrt r
  have hs : 0 < s := Real.sqrt_pos.2 hr
  have hsSq : s^2 = r := Real.sq_sqrt hr.le
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
  rw [Real.log_inv, Real.log_sqrt hr.le] at hlog
  have hh := mul_le_mul_of_nonneg_left hlog hs.le
  rw [mul_sub, mul_inv_cancel₀ hs.ne', mul_one] at hh
  have hl₀ : Real.log r ≤ 0 := Real.log_nonpos hr.le hr1
  have hlin : s * (1 + |Real.log r|) ≤ 2 := by
    rw [abs_of_nonpos hl₀]
    nlinarith only [hh, hs.le]
  have hsq := pow_le_pow_left₀ (mul_nonneg hs.le (by positivity : 0 ≤ 1 + |Real.log r|)) hlin 2
  rw [mul_pow, hsSq] at hsq
  norm_num at hsq
  exact hsq


/-- Recombine the oscillation and mean on the ball at a subcritical
exponent, retaining the stronger (r^{q+2}) estimate. -/
theorem normal_chain_local_subcritical_l2
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (hf : MemLp f 2 μ)
    (A : ℝ) (hMean : (∫ x, f x ∂μ) = μ.real Set.univ * A)
    (n q : ℕ) {r U D H : ℝ} (hr : 0 < r)
    (hVol : μ.real Set.univ ≤ U * r^(n + 1))
    (hOsc : (∫ x, (f x - A)^2 ∂μ) ≤ D * r^(q + 2))
    (hMeanBound : |A| ≤ H * r^(((q : ℝ) + 1 - (n : ℝ)) / 2)) :
    (∫ x, (f x)^2 ∂μ) ≤ (D + U * H^2) * r^(q + 2) := by
  let θ : ℝ := (q : ℝ) + 1 - (n : ℝ)
  have hθ : (r^(θ / 2))^2 = r^θ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr.le]
    congr 1
    ring
  have hASq := pow_le_pow_left₀ (abs_nonneg A) hMeanBound 2
  change |A|^2 ≤ (H * r^(θ / 2))^2 at hASq
  rw [sq_abs, mul_pow, hθ] at hASq
  have hVol₀ : 0 ≤ U * r^(n + 1) := measureReal_nonneg.trans hVol
  have hSumPow : r^(n + 1) * r^θ = r^(q + 2) := by
    rw [← Real.rpow_natCast r (n + 1), ← Real.rpow_add hr,
      show ((n + 1 : ℕ) : ℝ) + θ = ((q + 2 : ℕ) : ℝ) by dsimp [θ]; push_cast; ring,
      Real.rpow_natCast]
  rw [normal_chain_mean_square_decomposition μ f hf A hMean]
  calc
    _ ≤ D * r^(q + 2) + (U * r^(n + 1)) * (H^2 * r^θ) :=
      add_le_add hOsc (mul_le_mul hVol hASq (sq_nonneg _) hVol₀)
    _ = D * r^(q + 2) + (U * H^2) * (r^(n + 1) * r^θ) := by ring
    _ = _ := by rw [hSumPow]; ring

/-- The borderline volume times logarithm term is absorbed into (r^n),
with no loss of a logarithm in the next radial step. -/
theorem normal_chain_local_borderline_l2
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (hf : MemLp f 2 μ)
    (A : ℝ) (hMean : (∫ x, f x ∂μ) = μ.real Set.univ * A)
    (n : ℕ) {r U D H : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hU : 0 ≤ U) (hD : 0 ≤ D)
    (hVol : μ.real Set.univ ≤ U * r^(n + 1))
    (hOsc : (∫ x, (f x - A)^2 ∂μ) ≤ D * r^(n + 1))
    (hMeanBound : |A| ≤ H * (1 + |Real.log r|)) :
    (∫ x, (f x)^2 ∂μ) ≤ (D + 4 * U * H^2) * r^n := by
  have hASq := pow_le_pow_left₀ (abs_nonneg A) hMeanBound 2
  rw [sq_abs, mul_pow] at hASq
  have hVol₀ : 0 ≤ U * r^(n + 1) := measureReal_nonneg.trans hVol
  have hRR : r^(n + 1) ≤ r^n := by
    rw [pow_succ]
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hr1 (pow_nonneg hr.le n))
  have hLog := normal_chain_logarithm_uniform hr hr1
  rw [normal_chain_mean_square_decomposition μ f hf A hMean]
  calc
    _ ≤ D * r^(n + 1) + (U * r^(n + 1)) * (H^2 * (1 + |Real.log r|)^2) :=
      add_le_add hOsc (mul_le_mul hVol hASq (sq_nonneg _) hVol₀)
    _ = D * r^(n + 1) + (U * H^2 * r^n) * (r * (1 + |Real.log r|)^2) := by
      rw [pow_succ]
      ring
    _ ≤ D * r^n + (U * H^2 * r^n) * 4 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hRR hD)
        (mul_le_mul_of_nonneg_left hLog (by positivity))
    _ = _ := by ring


/-- A constant limit must be zero if the trace discrepancies converge in
(L^2) against the moving area probabilities and all traces are centered.
No weak limit of the area probabilities is needed. -/
theorem normal_chain_centered_traces_kill_constant
    (μ : ℕ → Measure X) (u : ℕ → X → ℝ) (c : ℝ)
    (hμ : ∀ i, μ i univ = 1) (hu : ∀ i, MemLp (u i) 2 (μ i))
    (hCenter : ∀ i, (∫ x, u i x ∂μ i) = 0)
    (hTrace : Tendsto (fun i => ∫ x, (u i x - c)^2 ∂μ i) atTop (𝓝 0)) :
    c = 0 := by
  have hBound (i : ℕ) : |c| ≤ Real.sqrt (∫ x, (u i x - c)^2 ∂μ i) := by
    let : IsFiniteMeasure (μ i) := ⟨by rw [hμ i]; exact ENNReal.one_lt_top⟩
    have hOne : MemLp (fun _ : X => (1 : ℝ)) 2 (μ i) := memLp_const 1
    have hA : MemLp (fun x => u i x - c) 2 (μ i) := (hu i).sub (memLp_const c)
    have hc := normal_chain_local_cauchy (μ i) (fun x => u i x - c) (fun _ => 1) hA hOne
    simp only [mul_one, one_pow, integral_const, smul_eq_mul, measureReal_def, hμ i,
      ENNReal.toReal_one, Real.sqrt_one] at hc
    rw [integral_sub ((hu i).integrable (by norm_num)) (integrable_const c),
      integral_const, measureReal_def, hμ i, ENNReal.toReal_one, one_smul, hCenter i,
      zero_sub, abs_neg] at hc
    exact hc
  have hRight : Tendsto (fun i => Real.sqrt (∫ x, (u i x - c)^2 ∂μ i)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hTrace
  exact abs_nonpos_iff.mp (ge_of_tendsto' hRight hBound)

end YauGap.Spectral
