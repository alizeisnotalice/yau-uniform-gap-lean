module

public import YauGap.Sampling.VolumeLocalOscillation
public import YauGap.Sampling.VolumeCenter
public import YauGap.Sampling.VolumeHeatAverage
public import YauGap.Sampling.VolumePointwise

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- The dimensionless coefficient in the heat-averaged Riesz bound. -/
noncomputable def heatLocalRieszCoefficient (Q : ℝ≥0∞) (A Cπ CV p q : ℝ) : ℝ≥0∞ :=
  Q * ENNReal.ofReal A ^ (1 / p) *
    ((ENNReal.ofReal Cπ) ^ (q - 1) * ENNReal.ofReal CV) ^ (1 / q) *
      (∑' j : ℕ, ((1 / 2 : ℝ≥0∞) ^ (1 / q : ℝ)) ^ j)

/-- The exact pointwise estimate follows from a local Riesz inequality
for the actual averaging region, with both oscillations controlled by
the same centered maximal function. The trace heat term uses the
actual comparison mass and remains valid at every positive mass. -/
theorem pointwise_volume_input_of_localRiesz_and_heat
    (ν μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (κ : Kernel X X) [IsMarkovKernel κ] (B : Set X) (hB : 0 < μ B)
    (x : X) (n : ℕ) {r₀ r CV Cπ A p q : ℝ} (hr₀ : 0 < r₀) (h_radius_order : r₀ ≤ r)
    (hr : 0 < r) (hCV : 0 ≤ CV)
    (hCπ : 0 ≤ Cπ) (hA : 0 ≤ A) (hpq : p.HolderConjugate q) (hq : 1 ≤ q)
    (radius : ℕ → ℝ) (h_family : ∀ j, ∃ i, radius i = 2 * volumeDyadicRadius r j)
    (h_radius : ∃ i, radius i = 3 * r) (h_pos : ∀ i, ν (ball x (radius i)) ≠ 0)
    (h_volume : ∀ j : ℕ, ∀ y, ν (ball y (2 * volumeDyadicRadius r j)) ≤
      ENNReal.ofReal (CV * (volumeDyadicRadius r j) ^ (n + 1)))
    (h_large : ν (ball x (3 * r)) ≤ ENNReal.ofReal (A * r ^ (n + 1)))
    (h_heat : ∀ j : ℕ, ∀ y, (volumeHeatAverage κ μ B) (ball y (2 * volumeDyadicRadius r j)) ≤
      ENNReal.ofReal (Cπ * (volumeDyadicRadius r j) ^ n / r ^ n))
    (h_half : 1 / 2 ≤ (volumeHeatAverage κ μ B).real (ball x r₀))
    (f : X → ℝ≥0∞) (hf : Measurable f) (z : X → ℝ) (hz : Measurable z)
    (hz_int : Integrable z (volumeHeatAverage κ μ B))
    (hz_sq : Integrable (fun y => z y ^ 2) (volumeHeatAverage κ μ B))
    (average : ℝ) (Q : ℝ≥0∞) (hQ : Q ≠ ∞)
    (h_max : centeredVolumeMaximal ν radius (fun y => f y ^ p) x ≠ ∞)
    (h_Riesz : ∀ y ∈ ball x r₀,
      ENNReal.ofReal |z y - average| ≤
        Q * (∫⁻ v, f v * volumeSegmentKernel n r v y ∂ν)) :
    ENNReal.ofReal (z x ^ 2) ≤
      ENNReal.ofReal (3 * (Q.toReal * (2 * CV)) ^ 2 +
          12 * (heatLocalRieszCoefficient Q A Cπ CV p q).toReal ^ 2) *
        ENNReal.ofReal (r ^ 2) * (centeredVolumeMaximal ν radius (fun y => f y ^ p) x ^ (2 / p)) +
      (12 : ℝ≥0∞) * ENNReal.ofReal (1 / μ.real B) *
        (∫⁻ y in B, ENNReal.ofReal (z y ^ 2) + volumeHeatFluctuation κ z y ∂μ) := by
  let π := volumeHeatAverage κ μ B
  letI : IsProbabilityMeasure π := volumeHeatAverage_isProbabilityMeasure κ μ B hB
  let S := ball x r₀
  let π₀ := π.restrict S
  let M := centeredVolumeMaximal ν radius (fun y => f y ^ p) x
  let G := M ^ (2 / p : ℝ)
  let α := Q.toReal * (2 * CV)
  let b := heatLocalRieszCoefficient Q A Cπ CV p q
  have h_b : b ≠ ∞ := by
    unfold b heatLocalRieszCoefficient
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top hQ (ENNReal.rpow_ne_top_of_nonneg (by positivity [hpq.pos]) ENNReal.ofReal_ne_top))
        (ENNReal.rpow_ne_top_of_nonneg (by positivity [hpq.symm.pos])
          (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 hq) ENNReal.ofReal_ne_top)
            ENNReal.ofReal_ne_top)))
      (volumeAnnular_geometric_weight_ne_top hpq.symm.pos)
  have hGfin : G ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity [hpq.pos]) h_max
  have hroot : G ^ (1 / 2 : ℝ) = M ^ (1 / p : ℝ) := by
    dsimp only [G]
    rw [← ENNReal.rpow_mul]
    congr 1
    ring
  have hroot_real : (G ^ (1 / 2 : ℝ)).toReal = Real.sqrt G.toReal := by
    rw [← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  have h_center := centered_volumeSegment_potential_le_radius_mul_maximal ν radius f hf x n hr hCV hpq
    (fun j => h_volume j x) (fun j => by
      obtain ⟨i, hi⟩ := h_family j
      simpa only [hi] using h_pos i) h_family
  have h_ctr' : ENNReal.ofReal |z x - average| ≤
      Q * ENNReal.ofReal (CV * (2 * r)) * G ^ (1 / 2 : ℝ) := by
    rw [hroot]
    exact (h_Riesz x (mem_ball_self hr₀)).trans ((mul_le_mul_right h_center Q).trans_eq (by
      change Q * (ENNReal.ofReal (CV * (2 * r)) * M ^ (1 / p)) = _
      ac_rfl))
  have h_ctr : |z x - average| ≤ α * r * Real.sqrt G.toReal := by
    have hfin : Q * ENNReal.ofReal (CV * (2 * r)) * G ^ (1 / 2 : ℝ) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hQ ENNReal.ofReal_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hGfin)
    have hreal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).2 h_ctr'
    rw [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), hroot_real] at hreal
    convert hreal using 1
    dsimp only [α]
    ring
  have h_in (j : ℕ) (y : X) : π₀ (ball y (2 * volumeDyadicRadius r j)) ≤
      ENNReal.ofReal (Cπ * (volumeDyadicRadius r j) ^ n / r ^ n) :=
    (Measure.restrict_le_self _).trans (h_heat j y)
  have h_πmass : π₀ univ ≤ 1 := by
    rw [← measure_univ (μ := π)]
    exact Measure.restrict_le_self _
  have h_πretained : ∀ᵐ y ∂π₀, y ∈ S := ae_restrict_mem measurableSet_ball
  have h_πsupp : ∀ᵐ y ∂π₀, y ∈ ball x r := h_πretained.mono (ball_subset_ball h_radius_order)
  have h_part : (∫⁻ v in ball x (3 * r), f v ^ p ∂ν) ≤
      ENNReal.ofReal (A * r ^ (n + 1)) * G ^ (p / 2) := by
    have h_recover : G ^ (p / 2) = M := by
      dsimp only [G]
      rw [← ENNReal.rpow_mul, show (2 / p) * (p / 2) = (1 : ℝ) by field_simp [hpq.pos.ne'],
        ENNReal.rpow_one]
    obtain ⟨i, hi⟩ := h_radius
    have h := setLIntegral_ball_rpow_le_maximal_mul_volume ν radius f p x i
      (h_pos i) (measure_ne_top ν _)
    rw [hi] at h
    rw [h_recover, mul_comm (ENNReal.ofReal (A * r ^ (n + 1))) M]
    exact h.trans (mul_le_mul_right h_large _)
  have h_osc_bound : (∫⁻ y, ENNReal.ofReal |z y - average| ∂π₀) ≤
      b * ENNReal.ofReal r * G ^ (1 / 2 : ℝ) :=
    heat_oscillation_le_radius_mul_maximal ν π₀ x n hr hCπ hCV hA hpq hq h_in h_volume
      h_πmass h_πsupp Q hQ f (fun y => ENNReal.ofReal |z y - average|) hf
      (h_πretained.mono h_Riesz) G h_part
  have h_oscInt : IntegrableOn (fun y => |z y - average|) S π :=
    ((hz_int.sub (integrable_const _)).abs).integrableOn
  have h_osc : (∫ y in S, |z y - average| ∂π) ≤ b.toReal * r * Real.sqrt G.toReal := by
    have hann : 0 ≤ᵐ[π₀] (fun y => |z y - average|) := Eventually.of_forall (fun _ => abs_nonneg _)
    have hfin : b * ENNReal.ofReal r * G ^ (1 / 2 : ℝ) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top h_b ENNReal.ofReal_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hGfin)
    have hlex := (ENNReal.toReal_le_toReal
      ((hasFiniteIntegral_iff_ofReal hann).1 h_oscInt.hasFiniteIntegral).ne hfin).2 h_osc_bound
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le, hroot_real] at hlex
    rw [integral_eq_lintegral_of_nonneg_ae hann h_oscInt.aestronglyMeasurable]
    exact hlex
  have h := pointwise_volume_input_of_heat_local_moment π μ S B z hz hz_sq h_half x
    (fun y => ENNReal.ofReal (z y ^ 2)) (volumeHeatFluctuation κ z) hr
    (by positivity : 0 ≤ α) (ENNReal.toReal_nonneg (a := b)) ENNReal.toReal_nonneg
    h_ctr h_oscInt h_osc (lintegral_volumeHeatAverage_square_le_trace_add_fluctuation κ μ B hB z hz)
  simpa only [ENNReal.ofReal_toReal hGfin, G, M, α, b] using h

end YauGap.Sampling
