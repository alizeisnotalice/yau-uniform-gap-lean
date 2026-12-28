module

public import YauGap.Sampling.LocalRieszPower

/-! # Exact first-order positive potential row with its radius factor -/

@[expose] public noncomputable section

namespace YauGap.Sampling

open Set MeasureTheory Metric
open scoped ENNReal

variable {Z:Type*} [PseudoMetricSpace Z] [SecondCountableTopology Z]
  [MeasurableSpace Z] [BorelSpace Z]

/-- The explicit unrestricted comparison radius for an order-one
potential. Only the growth balls at the given center are required; the
measure may even be infinite globally. -/
theorem localInversePower_firstOrder_bound (η:Measure Z) (n:ℕ) (hn:1≤n) (p:Z)
    {K R:ℝ} (hK:0≤K) (hR:0<R)
    (hGrowth:∀ s:ℝ,0<s→s≤2*R→η (ball p s)≤ENNReal.ofReal (K*s^n)) :
    (∫⁻ y,localInversePower ((n:ℝ)-1) R p y∂η)≤
      ENNReal.ofReal (K*2^n*2*R) := by
  let G (j:ℕ) := (K*2^n)*volumeDyadicRadius R j
  have hGa (j:ℕ) : G j=(K*2^n)*(R*(1/2:ℝ)^j) := by
    dsimp [G,volumeDyadicRadius]
    rw [div_eq_mul_inv,one_div,inv_pow]
  have hS : Summable G := by
    have H : Summable (fun j:ℕ=>(1/2:ℝ)^j) :=
      summable_geometric_of_abs_lt_one (by norm_num)
    exact (((H.mul_left R).mul_left (K*2^n)).congr (fun j=> (hGa j).symm))
  have hGnn (j:ℕ) : 0≤G j := mul_nonneg (by positivity) (volumeDyadicRadius_pos hR j).le
  have hGsum : ∑' j,G j = K*2^n*2*R := by
    simp_rw [hGa]
    rw [tsum_mul_left,tsum_mul_left,tsum_geometric_of_abs_lt_one (by norm_num : |(1/2:ℝ)|<1)]
    ring
  calc
    _≤∫⁻ y,∑' j,localInversePowerAnnulus ((n:ℝ)-1) (volumeDyadicRadius R j) p y∂η :=
      lintegral_mono (localInversePower_le_tsum_annulus _ hR p)
    _=∑' j,∫⁻ y,localInversePowerAnnulus ((n:ℝ)-1) (volumeDyadicRadius R j) p y∂η := by
      apply lintegral_tsum
      intro j
      exact ((measurable_localInversePowerAnnulus ((n:ℝ)-1) (volumeDyadicRadius R j)).comp
        (measurable_const.prodMk measurable_id)).aemeasurable
    _≤∑' j,ENNReal.ofReal (G j) := by
      apply ENNReal.tsum_le_tsum
      intro j
      have hs := volumeDyadicRadius_pos hR j
      have H := localInversePower_annulus_integral (a:=(n:ℝ)-1)
        (sub_nonneg.mpr (by exact_mod_cast hn)) hs η n K hK p
        (hGrowth _ (mul_pos (by norm_num) hs) (mul_le_mul_of_nonneg_left (volumeDyadicRadius_le_start hR.le j) (by norm_num)))
      rw [show (n:ℝ)-((n:ℝ)-1)=1 by ring,Real.rpow_one] at H
      exact H
    _=_ := by
      rw [←ENNReal.ofReal_tsum_of_nonneg hGnn hS,hGsum]

end YauGap.Sampling
