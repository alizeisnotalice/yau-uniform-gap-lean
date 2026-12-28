module

public import YauGap.Sampling.VolumeSphereLocal
public import YauGap.Sampling.VolumeSphereBudget
public import YauGap.Sampling.VolumeHeatCost

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory MeasureTheory.Measure Metric ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The full weighted estimate for a smooth ambient sphere function,
conditional on radial mass monotonicity and the intrinsic heat growth,
spread and diagonal action. The constant is chosen before the trace
measure, density threshold, function and spectral coefficients. -/
theorem exists_weighted_sphere_smooth_from_intrinsic_heat
    (n M : ℕ) (hn : 0 < n) (h_dim : Module.finrank ℝ F = n + 1 + 1)
    {d₀ A a C Θ p q : ℝ} (hd₀ : 0 < d₀) (hd_small : d₀ ≤ 1 / 3)
    (ha : 0 < a) (ha₁ : a ≤ 1) (hA : 1 ≤ A)
    (hM : (1 + A * a) * (A * 5 ^ n) ≤ (2 : ℝ) ^ M)
    (hC : 0 < C) (hΘ : 0 ≤ Θ) (hpq : p.HolderConjugate q) (hq : 1 ≤ q) (hp2 : p < 2)
    (hChoose : 2 * (9 + 2 * (n : ℝ)) ≤ C ^ 2) (h_small : 24 * C * (d₀ / 4) ≤ 1 / 2) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧
    ∀ {ι : Type*} (μ : Measure (sphere (0 : F) 1)) [IsFiniteMeasure μ]
      (σ : ℝ) (hσ : 0 < σ) (hmon : RadialMassGrowth μ n d₀ A)
      (κ : ℕ → Kernel (sphere (0 : F) 1) (sphere (0 : F) 1)) [∀ j, IsMarkovKernel (κ j)]
      (Z : F → ℝ) (hZ : ContDiff ℝ 1 Z)
      (eig b : ι → ℝ) (heig : ∀ i, 0 ≤ eig i) (hb : ∀ i, 0 ≤ b i)
      (hsum : Summable b) (henergy : Summable (fun i => eig i * b i)),
      (∀ j w ρ, 0 < ρ → ∀ᵐ y ∂μ, κ j y (ball w ρ) ≤
        ENNReal.ofReal (Θ * (ρ / volumeDyadicRadius (d₀ / 4) j) ^ n)) →
      (∀ j x, ∀ᵐ y ∂μ, (∫⁻ v, ENNReal.ofReal (dist v x ^ 2) ∂κ j y) ≤
        ENNReal.ofReal (dist y x ^ 2 + 2 * (n : ℝ) * volumeDyadicRadius (d₀ / 4) j ^ 2)) →
      (∀ j, κ j ∘ₘ μ = μ) →
      ((∫ x, Z x.1 ^ 2 ∂μ) = ∑' i, b i) →
      (∀ j, (∫ x, Z x.1 * (∫ y, Z y.1 ∂κ j x) ∂μ) =
        ∑' i, Real.exp (-(volumeDyadicRadius (d₀ / 4) j ^ 2 * eig i)) * b i) →
      (∫⁻ x in {x | densityRadius μ n σ d₀ x < d₀ / 4},
        ENNReal.ofReal (σ / densityRadius μ n σ d₀ x ^ 2) * ENNReal.ofReal (Z x.1 ^ 2)
        ∂samplingSphereVolume (n + 1)) ≤
        K * (ENNReal.ofReal σ * (∫⁻ x, (ENNReal.ofReal ‖sphereVolumeGradient Z x.1‖) ^ (2 : ℕ)
          ∂samplingSphereVolume (n + 1)) + (∫⁻ x, ENNReal.ofReal (Z x.1 ^ 2) ∂μ) +
          ENNReal.ofReal (∑' i, eig i * b i)) := by
  let R := d₀ / 4
  let radius := sphereVolumeMaximalRadii R C
  let C₁ := spherePointwiseSmoothCoefficient n C Θ p q
  let V := (12 : ℝ) ^ (n + 1) * (volumeChartUnitBall (n + 1)).toReal
  let D := (12 : ℝ≥0∞) * ENNReal.ofReal (V / a)
  let Kmax := ENNReal.ofReal ((2 : ℝ) ^ (2 / p) * (2 / p)) * (16 : ℝ≥0∞) ^ (n + 1) *
    ENNReal.ofReal (1 / (2 / p - 1))
  let Wtrace := ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k * ((M + (k + 1) * (n + 1) + 1 : ℕ) : ℝ≥0∞)
  let Wgeom := ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k
  let Wdyadic := ∑' j : ℕ, ENNReal.ofReal (volumeDyadicRadius R j ^ 2)
  let K₁ := C₁ * Kmax
  let K₂ := D * Wtrace
  let K₃ := D * (Wgeom * Wdyadic) * 2
  let K := K₁ + K₂ + K₃
  have h_finite := volume_trace_and_heat_constants_ne_top R M (n + 1)
  have h_C₁ : C₁ ≠ ∞ := ENNReal.ofReal_ne_top
  have h_K : K ≠ ∞ := by
    dsimp only [K, K₁, K₂, K₃]
    apply ENNReal.add_ne_top.2
    refine ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top h_C₁ ?_, ENNReal.mul_ne_top ?_ h_finite.1⟩,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ h_finite.2) (by norm_num)⟩
    · dsimp only [Kmax]; finiteness
    · dsimp only [D]; finiteness
    · dsimp only [D]; finiteness
  refine ⟨K, h_K, ?_⟩
  intro ι μ instμ σ hσ hmon κ instκ Z hZ eig b heig hb hsum henergy hgrowth hspread hstat hnorm hcross
  let S := sphere (0 : F) 1
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let ν : Measure S := samplingSphereVolume (n + 1)
  let z (v : S) := Z v.1
  let g (v : S) := ENNReal.ofReal ‖sphereVolumeGradient Z v.1‖
  let trace (v : S) := ENNReal.ofReal (z v ^ 2)
  let heat (j : ℕ) := volumeHeatFluctuation (κ j) z
  let e := ∑' i, eig i * b i
  let L₀ := ENNReal.ofReal (2 * e)
  have hz_cont : Continuous z := hZ.continuous.comp continuous_subtypeVal
  have hg_cont : Continuous (fun v : S => ‖sphereVolumeGradient Z v.1‖) :=
    (continuous_sphereVolumeGradient Z hZ).norm.comp continuous_subtypeVal
  have hg : Measurable g := hg_cont.measurable.ennreal_ofReal
  have hz : Measurable z := hz_cont.measurable
  obtain ⟨Lz_raw, hLz⟩ := (isCompact_range (continuous_abs.comp hz_cont)).bddAbove
  obtain ⟨Lg, hLg⟩ := (isCompact_range hg_cont).bddAbove
  let Lz := max Lz_raw 0
  have hz_bound (x : S) : |z x| ≤ Lz := (hLz (mem_range_self x)).trans (le_max_left _ _)
  have hg_bound (x : S) : g x ≤ ENNReal.ofReal Lg := ENNReal.ofReal_le_ofReal (hLg (mem_range_self x))
  have hLz0 : 0 ≤ Lz := le_max_right _ _
  have h_radius (i : ℕ) : 0 < radius i ∧ 4 * radius i ≤ 1 / 2 := by
    have h_b := sphereVolumeMaximalRadii_bounds (show 0 < R by dsimp only [R]; positivity) hC i
    exact ⟨h_b.1, by dsimp only [R] at h_b; linarith [h_b.2]⟩
  have hpoint (j k : ℕ) (x : S) (hx : x ∈ volumeCostCell μ n σ d₀ a (j, k)) :
      let r := volumeDyadicRadius R j
      let B := closedBall x (volumeShellRadius r k)
      trace x ≤ C₁ * ENNReal.ofReal (r ^ 2) *
        (centeredVolumeMaximal ν radius (fun v => g v ^ p) x ^ (2 / p)) +
        12 * ENNReal.ofReal (1 / μ.real B) * (∫⁻ y in B, trace y + heat j y ∂μ) := by
    dsimp only
    let r := volumeDyadicRadius R j
    let B := closedBall x (volumeShellRadius r k)
    have hr : 0 < r := volumeDyadicRadius_pos (by dsimp [R]; positivity) j
    have h_mass : 0 < μ.real B := (by positivity : 0 < (2 : ℝ) ^ k * (a * σ * r ^ (n - 1))).trans_le
      (volumeCostCell_mass_lower μ n j k hσ hd₀ ha ha₁ hx)
    have h_Bpos : 0 < μ B := by rw [← ENNReal.ofReal_toReal (measure_ne_top μ B)]; exact ENNReal.ofReal_pos.2 h_mass
    exact pointwise_volume_sphere_smooth_from_heat n hn h_dim μ (κ j) B measurableSet_closedBall h_Bpos
      Z hZ x (by dsimp [R]; positivity) hC hΘ hpq hq hChoose (by dsimp [R]; linarith) j
      ⟨Lz, hz_bound⟩ ⟨ENNReal.ofReal Lg, ENNReal.ofReal_ne_top, hg_bound⟩
      ((closedBall_subset_closedBall (volumeShellRadius_bounds hr k).2.le))
      (fun w ρ hρ => (hgrowth j w ρ hρ).filter_mono (ae_mono Measure.restrict_le_self))
      ((hspread j x).filter_mono (ae_mono Measure.restrict_le_self))
  have herror (j : ℕ) : (∫⁻ x, heat j x ∂μ) ≤ L₀ * ENNReal.ofReal (volumeDyadicRadius R j ^ 2) :=
    lintegral_volumeHeatFluctuation_le_dirichlet_of_expansion μ (κ j) (hstat j) z hz hLz0 hz_bound
      eig b heig hb (volumeDyadicRadius R j) hsum henergy hnorm (hcross j)
  have h_bound := weighted_sphere_volume_cost_from_local_heat n M h_dim μ C₁ 12 L₀ hn hσ hd₀ hd_small
    ha ha₁ hA (by norm_num) hM hmon radius h_radius g hg (ENNReal.ofReal Lg) ENNReal.ofReal_ne_top
    hg_bound hpq.lt hp2 trace trace heat ((hz.pow_const _).ennreal_ofReal)
    (fun j => measurable_volumeHeatFluctuation (κ j) z hz) hpoint herror
  let Xamb := ENNReal.ofReal σ * ∫⁻ x, g x ^ (2 : ℕ) ∂ν
  let Xtrace := ∫⁻ x, trace x ∂μ
  let Xenergy := ENNReal.ofReal e
  have hE : L₀ = 2 * Xenergy := by
    dsimp only [L₀, Xenergy]
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  have h_rewrite : (C₁ * ENNReal.ofReal σ) * (Kmax * ∫⁻ x, g x ^ (2 : ℕ) ∂ν) +
        D * (Wtrace * Xtrace + Wgeom * (L₀ * Wdyadic)) =
      K₁ * Xamb + K₂ * Xtrace + K₃ * Xenergy := by
    rw [hE, mul_add]
    dsimp only [K₁, K₂, K₃, Xamb]
    ac_rfl
  change _ ≤ K * (Xamb + Xtrace + Xenergy)
  refine (h_bound.trans_eq h_rewrite).trans ?_
  rw [mul_add, mul_add]
  exact add_le_add (add_le_add (mul_le_mul_left (by dsimp only [K]; exact le_self_add.trans le_self_add) _)
    (mul_le_mul_left (by dsimp only [K]; exact le_add_self.trans le_self_add) _))
    (mul_le_mul_left (by dsimp only [K]; exact le_add_self) _)

end YauGap.Sampling
