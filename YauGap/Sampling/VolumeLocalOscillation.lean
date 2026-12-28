module

public import YauGap.Sampling.VolumeSegment
public import YauGap.Sampling.VolumeScale

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Metric Set
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

omit [SecondCountableTopology X] [BorelSpace X] in
/-- A heat law retained on `B(x,r)` gives a potential supported in the
same fixed enlargement for every annulus of width at most `r`. -/
theorem volumeAnnularPotential_eq_zero_outside
    (π : Measure X) (x v : X) (n : ℕ) {s r : ℝ} (hs : s ≤ r)
    (hπ : ∀ᵐ y ∂π, y ∈ ball x r) (hv : v ∉ ball x (3 * r)) :
    volumeAnnularPotential π n s v = 0 := by
  classical
  have h_zero : ∀ᵐ y ∂π, volumeAnnularKernel n s v y = 0 := by
    filter_upwards [hπ] with y hy
    unfold volumeAnnularKernel
    apply indicator_of_notMem
    intro h
    change s ≤ dist y v ∧ dist y v < 2 * s at h
    refine hv (mem_ball.2 ?_)
    have htri := dist_triangle v y x
    rw [dist_comm v y] at htri
    linarith [mem_ball.1 hy, h.2]
  change (∫⁻ y, volumeAnnularKernel n s v y ∂π) = 0
  exact (lintegral_congr_ae h_zero).trans lintegral_zero

/-- Applying the annular estimate to the gradient cut off on a single
fixed enlargement is legitimate uniformly in the dyadic index. -/
theorem lintegral_mul_volumeAnnularPotential_localize
    (ν π : Measure X) (x : X) (n : ℕ) {s r : ℝ} (hs : s ≤ r)
    (hπ : ∀ᵐ y ∂π, y ∈ ball x r) (f : X → ℝ≥0∞) :
    (∫⁻ v, f v * volumeAnnularPotential π n s v ∂ν) =
      ∫⁻ v, (ball x (3 * r)).indicator f v * volumeAnnularPotential π n s v ∂ν := by
  classical
  apply lintegral_congr
  intro v
  by_cases hv : v ∈ ball x (3 * r)
  · rw [indicator_of_mem hv]
  · rw [volumeAnnularPotential_eq_zero_outside π x v n hs hπ hv, mul_zero, mul_zero]

/-- The heat-restricted oscillation in the pointwise estimate is
controlled by a single local gradient integral. This uses the
full dyadic kernel sum, with its shell-independent enlargement. -/
theorem heat_oscillation_le_local_gradient
    (ν π : Measure X) [SFinite ν] [SFinite π] (x : X) (n : ℕ)
    {r Cπ CV p q : ℝ} (hr : 0 < r)
    (hCπ : 0 ≤ Cπ) (hCV : 0 ≤ CV) (hpq : p.HolderConjugate q) (hq : 1 ≤ q)
    (hπgrowth : ∀ j : ℕ, ∀ v, π (ball v (2 * volumeDyadicRadius r j)) ≤
      ENNReal.ofReal (Cπ * (volumeDyadicRadius r j) ^ n / r ^ n))
    (hνgrowth : ∀ j : ℕ, ∀ y, ν (ball y (2 * volumeDyadicRadius r j)) ≤
      ENNReal.ofReal (CV * (volumeDyadicRadius r j) ^ (n + 1)))
    (hmass : π univ ≤ 1) (hπ : ∀ᵐ y ∂π, y ∈ ball x r)
    (Q : ℝ≥0∞) (hQ : Q ≠ ∞) (f d : X → ℝ≥0∞) (hf : Measurable f)
    (hpoint : ∀ᵐ y ∂π,
      d y ≤ Q * (∫⁻ v, f v * volumeSegmentKernel n r v y ∂ν)) :
    (∫⁻ y, d y ∂π) ≤ Q *
      (((∫⁻ v in ball x (3 * r), f v ^ p ∂ν) ^ (1 / p) *
        ((ENNReal.ofReal (Cπ / r ^ n)) ^ (q - 1) * ENNReal.ofReal (CV * r)) ^ (1 / q)) *
        (∑' j : ℕ, ((1 / 2 : ℝ≥0∞) ^ (1 / q : ℝ)) ^ j)) := by
  classical
  let f_local := (ball x (3 * r)).indicator f
  have h_flocal : Measurable f_local := hf.indicator measurableSet_ball
  have h_local_norm : (∫⁻ v, f_local v ^ p ∂ν) = ∫⁻ v in ball x (3 * r), f v ^ p ∂ν := by
    rw [← lintegral_indicator measurableSet_ball]
    apply lintegral_congr
    intro v
    change ((ball x (3 * r)).indicator f v) ^ p = (ball x (3 * r)).indicator (fun y => f y ^ p) v
    by_cases hv : v ∈ ball x (3 * r)
    · rw [indicator_of_mem hv, indicator_of_mem hv]
    · rw [indicator_of_notMem hv, indicator_of_notMem hv, ENNReal.zero_rpow_of_pos hpq.pos]
  have h_sum := tsum_lintegral_mul_volumeAnnularPotential_le ν π n hr hCπ hCV hpq hq
    hπgrowth hνgrowth hmass f_local h_flocal
  rw [h_local_norm] at h_sum
  refine (lintegral_segment_deviation_le_annular_sum ν π n hr Q hQ f d hf hpoint).trans ?_
  have h_local (j : ℕ) :
      (∫⁻ v, f v * volumeAnnularPotential π n (volumeDyadicRadius r j) v ∂ν) =
        ∫⁻ v, f_local v * volumeAnnularPotential π n (volumeDyadicRadius r j) v ∂ν :=
    lintegral_mul_volumeAnnularPotential_localize ν π x n (volumeDyadicRadius_le_start hr.le j) hπ f
  simp_rw [h_local]
  exact mul_le_mul_right h_sum _

/-- Inserting a local maximal-gradient bound gives the middle term of
the original pointwise estimate, with a finite constant independent of
the radius and the positive mass used to normalize the heat law. -/
theorem heat_oscillation_le_radius_mul_maximal
    (ν π : Measure X) [SFinite ν] [SFinite π] (x : X) (n : ℕ)
    {r Cπ CV A p q : ℝ} (hr : 0 < r)
    (hCπ : 0 ≤ Cπ) (hCV : 0 ≤ CV) (hA : 0 ≤ A) (hpq : p.HolderConjugate q) (hq : 1 ≤ q)
    (hπgrowth : ∀ j : ℕ, ∀ v, π (ball v (2 * volumeDyadicRadius r j)) ≤
      ENNReal.ofReal (Cπ * (volumeDyadicRadius r j) ^ n / r ^ n))
    (hνgrowth : ∀ j : ℕ, ∀ y, ν (ball y (2 * volumeDyadicRadius r j)) ≤
      ENNReal.ofReal (CV * (volumeDyadicRadius r j) ^ (n + 1)))
    (hmass : π univ ≤ 1) (hπ : ∀ᵐ y ∂π, y ∈ ball x r)
    (Q : ℝ≥0∞) (hQ : Q ≠ ∞) (f d : X → ℝ≥0∞) (hf : Measurable f)
    (hpoint : ∀ᵐ y ∂π,
      d y ≤ Q * (∫⁻ v, f v * volumeSegmentKernel n r v y ∂ν))
    (G : ℝ≥0∞)
    (h_grad : (∫⁻ v in ball x (3 * r), f v ^ p ∂ν) ≤
      ENNReal.ofReal (A * r ^ (n + 1)) * G ^ (p / 2)) :
    (∫⁻ y, d y ∂π) ≤
      (Q * ENNReal.ofReal A ^ (1 / p) *
        ((ENNReal.ofReal Cπ) ^ (q - 1) * ENNReal.ofReal CV) ^ (1 / q) *
          (∑' j : ℕ, ((1 / 2 : ℝ≥0∞) ^ (1 / q : ℝ)) ^ j)) *
        ENNReal.ofReal r * G ^ (1 / 2 : ℝ) := by
  let ρ := ENNReal.ofReal r
  have hρ : ρ ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hr
  have hρt : ρ ≠ ∞ := ENNReal.ofReal_ne_top
  have h_A : ENNReal.ofReal (A * r ^ (n + 1)) = ENNReal.ofReal A * ρ ^ ((n : ℝ) + 1) := by
    rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_pow hr.le, ← ENNReal.rpow_natCast]
    norm_num [ρ]
  have h_Cπ : ENNReal.ofReal (Cπ / r ^ n) = ENNReal.ofReal Cπ * ρ ^ (-(n : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos (pow_pos hr _), ENNReal.ofReal_pow hr.le,
      ENNReal.rpow_neg, ENNReal.rpow_natCast]
    rfl
  have h_CV : ENNReal.ofReal (CV * r) = ENNReal.ofReal CV * ρ := ENNReal.ofReal_mul hCV
  have h_local := heat_oscillation_le_local_gradient ν π x n hr hCπ hCV hpq hq
    hπgrowth hνgrowth hmass hπ Q hQ f d hf hpoint
  rw [h_A] at h_grad
  rw [h_Cπ, h_CV] at h_local
  refine h_local.trans ?_
  let W := ∑' j : ℕ, ((1 / 2 : ℝ≥0∞) ^ (1 / q : ℝ)) ^ j
  calc
    _ ≤ Q * (((ENNReal.ofReal A * ρ ^ ((n : ℝ) + 1) * G ^ (p / 2)) ^ (1 / p) *
        (((ENNReal.ofReal Cπ * ρ ^ (-(n : ℝ))) ^ (q - 1)) * (ENNReal.ofReal CV * ρ)) ^ (1 / q)) * W) := by
      exact mul_le_mul_right (mul_le_mul_left (mul_le_mul_left
        (ENNReal.rpow_le_rpow h_grad (by positivity [hpq.pos])) _) _) _
    _ = _ := by
      rw [volume_holder_shell_insert_maximal n hpq hq ρ hρ hρt]
      change _ = (Q * ENNReal.ofReal A ^ (1 / p) *
        ((ENNReal.ofReal Cπ) ^ (q - 1) * ENNReal.ofReal CV) ^ (1 / q) * W) * ρ * G ^ (1 / 2 : ℝ)
      ac_rfl

end YauGap.Sampling
