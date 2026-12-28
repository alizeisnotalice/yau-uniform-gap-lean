module

public import YauGap.Spectral.NormalChainLocal
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Metric Set

namespace YauGap.Spectral

/-- A terminal oscillation estimate on one common ball controls the
actual averages of both smaller balls, with the (r^{1/2}) modulus. -/
theorem normal_chain_nearby_ball_mean_comparison
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (hf : MemLp f 2 μ)
    (n : ℕ) (x y : X) {r : ℝ} (hr : 0 < r) (hxy : dist x y ≤ r)
    (A Bx By c D : ℝ) (hc : 0 < c) (hD : 0 ≤ D)
    (hVol : ∀ z, c * r ^ (n + 1) ≤ μ.real (ball z r))
    (hAvgX : (∫ z in ball x r, f z ∂μ) = μ.real (ball x r) * Bx)
    (hAvgY : (∫ z in ball y r, f z ∂μ) = μ.real (ball y r) * By)
    (hOsc : (∫ z in ball x (4 * r), (f z - A)^2 ∂μ) ≤ D * (4 * r) ^ (n + 2)) :
    |Bx - By| ≤ 2 * Real.sqrt (D * 4^(n + 2) / c) * Real.sqrt r := by
  let L := ball x (4 * r)
  have hInt : Integrable (fun z => (f z - A)^2) (μ.restrict L) := by
    have hLpA : MemLp (fun z => f z - A) 2 μ := hf.sub (memLp_const A)
    exact ((memLp_two_iff_integrable_sq hLpA.aestronglyMeasurable).mp hLpA).restrict
  have hCompare (z : X) (B : ℝ) (hz : dist z x ≤ r)
      (hAvg : (∫ w in ball z r, f w ∂μ) = μ.real (ball z r) * B) :
      |B - A| ≤ Real.sqrt (D * 4 ^ (n + 2) / c) * Real.sqrt r := by
    let N := μ.restrict (ball z r)
    have hN : N.real univ = μ.real (ball z r) := by
      rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def]
    have hLc : 0 < c * r ^ (n + 1) := mul_pos hc (pow_pos hr _)
    have hV : 0 < N.real univ := hLc.trans_le (hN.symm ▸ hVol z)
    have hSub : ball z r ⊆ L := by
      intro w hw
      have hTriangle := dist_triangle w z x
      change dist w x < 4 * r
      have hw' : dist w z < r := hw
      linarith only [hw', hTriangle, hz, hr]
    have hMeasure : N ≤ μ.restrict L := Measure.restrict_mono_set μ hSub
    have hLocal := normal_chain_mean_difference N f A B (hf.mono_measure Measure.restrict_le_self)
      hV (hN.symm ▸ hAvg)
    have hBound : (∫ w, (f w - A)^2 ∂N) ≤ D * (4 * r) ^ (n + 2) :=
      (integral_mono_measure hMeasure (ae_of_all _ fun _ => sq_nonneg _) hInt).trans hOsc
    have hRatio : (∫ w, (f w - A)^2 ∂N) / N.real univ ≤
        (D * 4 ^ (n + 2) / c) * r := by
      calc
        _ ≤ (D * (4 * r) ^ (n + 2)) / (c * r ^ (n + 1)) :=
          div_le_div₀ (mul_nonneg hD (pow_nonneg (by positivity) _))
            hBound hLc (hN.symm ▸ hVol z)
        _ = _ := by
          rw [mul_pow, show n + 2 = (n + 1) + 1 by rfl, pow_succ r (n + 1)]
          field_simp [hr.ne', hc.ne']
    exact hLocal.trans ((Real.sqrt_le_sqrt hRatio).trans_eq
      (Real.sqrt_mul (div_nonneg (mul_nonneg hD (pow_nonneg (by norm_num) _)) hc.le) r))
  have hx := hCompare x Bx (by simpa only [dist_self] using hr.le) hAvgX
  have hy := hCompare y By (by rwa [dist_comm]) hAvgY
  have hTri : |Bx - By| ≤ |Bx - A| + |By - A| := by
    calc
      _ = |(Bx - A) + (A - By)| := by
        congr 1
        ring
      _ ≤ |Bx - A| + |A - By| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm A By]
  exact hTri.trans ((add_le_add hx hy).trans_eq (by ring))

end YauGap.Spectral
