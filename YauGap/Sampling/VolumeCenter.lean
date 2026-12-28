module

public import YauGap.Sampling.VolumeSegment
public import YauGap.Sampling.VolumeMaximal

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory Metric Set
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- The local `L^p` integral is bounded by the maximal value times the
volume of any ball in the centered family. -/
theorem setLIntegral_ball_rpow_le_maximal_mul_volume
    (ν : Measure X) (radius : ℕ → ℝ) (f : X → ℝ≥0∞) (p : ℝ)
    (x : X) (j : ℕ) (hvol : ν (ball x (radius j)) ≠ 0)
    (hfin : ν (ball x (radius j)) ≠ ∞) :
    (∫⁻ y in ball x (radius j), f y ^ p ∂ν) ≤
      centeredVolumeMaximal ν radius (fun y => f y ^ p) x * ν (ball x (radius j)) := by
  have h_dom : (∫⁻ y in ball x (radius j), f y ^ p ∂ν) / ν (ball x (radius j)) ≤
      centeredVolumeMaximal ν radius (fun y => f y ^ p) x := by
    rw [centeredVolumeMaximal]
    exact le_iSup (fun i => (∫⁻ y in ball x (radius i), f y ^ p ∂ν) / ν (ball x (radius i))) j
  exact (ENNReal.div_le_iff_le_mul (Or.inl hvol) (Or.inl hfin)).1 h_dom

/-- Hölder converts a maximal `L^p` bound into a bound for an
unnormalized `L^1` integral on the same ball. -/
theorem setLIntegral_ball_le_maximal_rpow_mul_volume
    (ν : Measure X) (radius : ℕ → ℝ) (f : X → ℝ≥0∞) (hf : Measurable f)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (x : X) (j : ℕ) (hvol : ν (ball x (radius j)) ≠ 0)
    (hfin : ν (ball x (radius j)) ≠ ∞) :
    (∫⁻ y in ball x (radius j), f y ∂ν) ≤
      (centeredVolumeMaximal ν radius (fun y => f y ^ p) x) ^ (1 / p) *
        ν (ball x (radius j)) := by
  let b := ball x (radius j)
  let M := centeredVolumeMaximal ν radius (fun y => f y ^ p) x
  have h_holder := ENNReal.lintegral_mul_le_Lp_mul_Lq (ν.restrict b) hpq
    (f := f) (g := fun _ : X => (1 : ℝ≥0∞)) hf.aemeasurable aemeasurable_const
  have hp : 0 ≤ (1 / p : ℝ) := by positivity [hpq.pos]
  calc
    (∫⁻ y in b, f y ∂ν) ≤
        (∫⁻ y in b, f y ^ p ∂ν) ^ (1 / p) * ν b ^ (1 / q) := by
      simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul, Measure.restrict_apply_univ]
        using h_holder
    _ ≤ (M * ν b) ^ (1 / p) * ν b ^ (1 / q) := mul_le_mul_left
      (ENNReal.rpow_le_rpow (setLIntegral_ball_rpow_le_maximal_mul_volume ν radius f p x j hvol hfin) hp) _
    _ = M ^ (1 / p) * ν b := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp, mul_assoc, ← ENNReal.rpow_add _ _ hvol hfin]
      rw [one_div, one_div, hpq.inv_add_inv_eq_one, ENNReal.rpow_one]

/-- The geometric sum of the nonnegative dyadic radii is exactly twice
the starting radius. -/
theorem tsum_ofReal_volumeDyadicRadius {r : ℝ} (hr : 0 < r) :
    (∑' j : ℕ, ENNReal.ofReal (volumeDyadicRadius r j)) = ENNReal.ofReal (2 * r) := by
  have h_scale (j : ℕ) : ENNReal.ofReal (volumeDyadicRadius r j) =
      ENNReal.ofReal r * (1 / 2 : ℝ≥0∞) ^ j := by
    rw [volumeDyadicRadius, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    rw [ENNReal.ofReal_ofNat, div_eq_mul_inv, ENNReal.inv_pow, one_div]
  simp_rw [h_scale, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hhalf : (1 - (1 / 2 : ℝ≥0∞))⁻¹ = 2 := by norm_num
  rw [hhalf, mul_comm, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- The centered local Riesz potential is bounded by the same maximal
function used for the heat average. The estimate sums all annuli down
to the center, and uses the ambient volume upper bound at each radius. -/
theorem centered_volumeSegment_potential_le_radius_mul_maximal
    (ν : Measure X) (radius : ℕ → ℝ) (f : X → ℝ≥0∞) (hf : Measurable f)
    (x : X) (n : ℕ) {r CV p q : ℝ} (hr : 0 < r) (hCV : 0 ≤ CV) (hpq : p.HolderConjugate q)
    (hνgrowth : ∀ j : ℕ, ν (ball x (2 * volumeDyadicRadius r j)) ≤
      ENNReal.ofReal (CV * (volumeDyadicRadius r j) ^ (n + 1)))
    (hvol : ∀ j : ℕ, ν (ball x (2 * volumeDyadicRadius r j)) ≠ 0)
    (hrad : ∀ j : ℕ, ∃ i : ℕ, radius i = 2 * volumeDyadicRadius r j) :
    (∫⁻ v, f v * volumeSegmentKernel n r v x ∂ν) ≤
      ENNReal.ofReal (CV * (2 * r)) *
        (centeredVolumeMaximal ν radius (fun y => f y ^ p) x) ^ (1 / p) := by
  classical
  let M := centeredVolumeMaximal ν radius (fun y => f y ^ p) x ^ (1 / p)
  have h_annulus (j : ℕ) :
      (∫⁻ v, f v * volumeAnnularKernel n (volumeDyadicRadius r j) v x ∂ν) ≤
        (ENNReal.ofReal CV * M) * ENNReal.ofReal (volumeDyadicRadius r j) := by
    let s := volumeDyadicRadius r j
    have hs : 0 < s := volumeDyadicRadius_pos hr j
    have htop : ν (ball x (2 * s)) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hνgrowth j)
    obtain ⟨i, hi⟩ := hrad j
    change radius i = 2 * s at hi
    have h_grad : (∫⁻ v in ball x (2 * s), f v ∂ν) ≤ M * ν (ball x (2 * s)) := by
      have h := setLIntegral_ball_le_maximal_rpow_mul_volume ν radius f hf hpq x i
        (by simpa only [hi] using hvol j) (by simpa only [hi] using htop)
      simpa only [hi] using h
    have h_kernel (v : X) :
        f v * volumeAnnularKernel n s v x ≤
          (ball x (2 * s)).indicator (fun y => ENNReal.ofReal (1 / s ^ n) * f y) v := by
      rw [volumeAnnularKernel_symm]
      refine (mul_le_mul_right (volumeAnnularKernel_le_ball n hs x v) _).trans_eq ?_
      by_cases hv : v ∈ ball x (2 * s)
      · simp only [indicator_of_mem hv, mul_comm]
      · simp only [indicator_of_notMem hv, mul_zero]
    calc
      _ ≤ ∫⁻ v, (ball x (2 * s)).indicator (fun y => ENNReal.ofReal (1 / s ^ n) * f y) v ∂ν :=
        lintegral_mono h_kernel
      _ = ENNReal.ofReal (1 / s ^ n) * ∫⁻ v in ball x (2 * s), f v ∂ν := by
        rw [lintegral_indicator measurableSet_ball, lintegral_const_mul _ hf]
      _ ≤ ENNReal.ofReal (1 / s ^ n) * (M * ENNReal.ofReal (CV * s ^ (n + 1))) :=
        mul_le_mul_right (h_grad.trans (mul_le_mul_right (hνgrowth j) _)) _
      _ = _ := by
        have hfactor : ENNReal.ofReal (1 / s ^ n) * ENNReal.ofReal (CV * s ^ (n + 1)) =
            ENNReal.ofReal CV * ENNReal.ofReal s := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hCV, pow_succ]
          congr 1
          field_simp [hs.ne']
        rw [mul_left_comm, hfactor]
        ac_rfl
  calc
    _ ≤ ∫⁻ v, ∑' j : ℕ, f v * volumeAnnularKernel n (volumeDyadicRadius r j) v x ∂ν := by
      apply lintegral_mono
      intro v
      change f v * volumeSegmentKernel n r v x ≤
        ∑' j : ℕ, f v * volumeAnnularKernel n (volumeDyadicRadius r j) v x
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right (volumeSegmentKernel_le_tsum_annular n hr v x) _
    _ = ∑' j : ℕ, ∫⁻ v, f v * volumeAnnularKernel n (volumeDyadicRadius r j) v x ∂ν := by
      apply lintegral_tsum
      intro j
      exact (hf.mul ((measurable_volumeAnnularKernel n _).comp
        (measurable_id.prodMk measurable_const))).aemeasurable
    _ ≤ ∑' j : ℕ, (ENNReal.ofReal CV * M) * ENNReal.ofReal (volumeDyadicRadius r j) :=
      tsum_le_tsum h_annulus
    _ = _ := by
      rw [ENNReal.tsum_mul_left, tsum_ofReal_volumeDyadicRadius hr, ENNReal.ofReal_mul hCV]
      dsimp only [M]
      ac_rfl

end YauGap.Sampling
