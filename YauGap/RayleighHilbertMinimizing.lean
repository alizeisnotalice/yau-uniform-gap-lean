module

public import YauGap.RayleighHilbert
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter MeasureTheory Set

namespace YauGap

variable {n : ℕ} {M : Set (E (n + 2))}

theorem surfaceMass_mul (hM : Hypersurface M) {f : E (n + 2) → ℝ}
    (hf : Continuous f) (t : ℝ) :
    surfaceMass M (fun x => t * f x) = t ^ 2 * surfaceMass M f := by
  have htf : Continuous (fun x => t * f x) := continuous_const.mul hf
  rw [← surfaceL2_norm_sq hM htf, surfaceL2_mul hM hf, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, surfaceL2_norm_sq]

theorem dirichletEnergy_mul (hM : Hypersurface M) {f : E (n + 2) → ℝ}
    (hf : ContDiff ℝ 1 f) (t : ℝ) :
    dirichletEnergy M (fun x => t * f x) = t ^ 2 * dirichletEnergy M f := by
  rw [← surfaceGradientL2_norm_sq hM (contDiff_const.mul hf), surfaceGradientL2_mul hM hf,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, surfaceGradientL2_norm_sq]

/-- Normalization preserves zero mean and turns the quotient into the energy at unit mass. -/
theorem exists_rayleigh_normalization (hM : Hypersurface M) {f : E (n + 2) → ℝ}
    (hf : RayleighTest M f) :
    ∃ g, RayleighTest M g ∧ surfaceMass M g = 1 ∧ dirichletEnergy M g = rayleighQuotient M f := by
  let c := (Real.sqrt (surfaceMass M f))⁻¹
  let g (x : E (n + 2)) := c * f x
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul hf.1
  have hmean : (∫ x, g x ∂surfaceMeasure M) = 0 := by
    change (∫ x, c * f x ∂surfaceMeasure M) = 0
    rw [integral_const_mul, hf.2.1, mul_zero]
  have hc2 : c ^ 2 = (surfaceMass M f)⁻¹ := by
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt hf.2.2.le]
  have hm : surfaceMass M g = 1 := by
    change surfaceMass M (fun x => c * f x) = 1
    rw [surfaceMass_mul hM hf.1.continuous c, hc2, inv_mul_cancel₀ hf.2.2.ne']
  refine ⟨g, ⟨hg, hmean, by rw [hm]; exact zero_lt_one⟩, hm, ?_⟩
  change dirichletEnergy M (fun x => c * f x) = rayleighQuotient M f
  rw [dirichletEnergy_mul hM (hf.1.of_le (by simp)) c, hc2, rayleighQuotient, div_eq_inv_mul]

/-- Smooth zero-mean tests with unit mass and energies tending to the Rayleigh infimum. -/
structure RayleighMinSequence (M : Set (E (n + 2))) where
  toFun : ℕ → E (n + 2) → ℝ
  smooth (j : ℕ) : ContDiff ℝ ∞ (toFun j)
  mean_zero (j : ℕ) : (∫ x, toFun j x ∂surfaceMeasure M) = 0
  mass_one (j : ℕ) : surfaceMass M (toFun j) = 1
  energy_tendsto : Tendsto (fun j => dirichletEnergy M (toFun j)) atTop (𝓝 (firstRayleighValue M))

theorem RayleighMinSequence.test (s : RayleighMinSequence M) (j : ℕ) :
    RayleighTest M (s.toFun j) :=
  ⟨s.smooth j, s.mean_zero j, by rw [s.mass_one]; exact zero_lt_one⟩

theorem exists_rayleighMinSequence (hM : Hypersurface M) (hn : 0 < n) :
    Nonempty (RayleighMinSequence M) := by
  have hex (j : ℕ) := exists_rayleighTest_lt_firstRayleighValue_add hM hn
    (show 0 < (1 : ℝ) / ((j : ℝ) + 1) by positivity)
  choose f htest hnear using hex
  choose g hg hm hE using fun j => exists_rayleigh_normalization hM (htest j)
  refine ⟨⟨g, fun j => (hg j).1, fun j => (hg j).2.1, hm, ?_⟩⟩
  have htop : Tendsto (fun j : ℕ => firstRayleighValue M + 1 / ((j : ℝ) + 1))
      atTop (𝓝 (firstRayleighValue M)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) :
        Tendsto _ _ (𝓝 (firstRayleighValue M + 0)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
  · intro j
    change firstRayleighValue M ≤ dirichletEnergy M (g j)
    rw [hE j]
    exact firstRayleighValue_le (htest j)
  · intro j
    change dirichletEnergy M (g j) ≤ firstRayleighValue M + 1 / ((j : ℝ) + 1)
    rw [hE j]
    exact (hnear j).le

namespace RayleighMinSequence

theorem exists_energy_bound (s : RayleighMinSequence M) :
    ∃ B : ℝ, ∀ j, dirichletEnergy M (s.toFun j) ≤ B := by
  obtain ⟨B, hB⟩ := (isBounded_iff_bddBelow_bddAbove.mp
    (Metric.isBounded_range_of_tendsto _ s.energy_tendsto)).2
  exact ⟨B, fun j => hB ⟨j, rfl⟩⟩

/-- Reindexing along any sequence tending to infinity preserves the normalization and infimum. -/
def reindex (s : RayleighMinSequence M) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    RayleighMinSequence M where
  toFun := s.toFun ∘ φ
  smooth j := s.smooth (φ j)
  mean_zero j := s.mean_zero (φ j)
  mass_one j := s.mass_one (φ j)
  energy_tendsto := s.energy_tendsto.comp hφ

/-- The scalar (L^2) representatives of the minimizing sequence. -/
def valuesL2 (s : RayleighMinSequence M) (hM : Hypersurface M) :
    ℕ → Lp ℝ 2 (surfaceMeasure M) :=
  fun j => surfaceL2 hM (s.toFun j) (s.smooth j).continuous

/-- The vector-valued (L^2) representatives of the minimizing sequence's gradients. -/
def gradientsL2 (s : RayleighMinSequence M) (hM : Hypersurface M) :
    ℕ → Lp (E (n + 2)) 2 (surfaceMeasure M) :=
  fun j => surfaceGradientL2 hM (s.toFun j) ((s.smooth j).of_le (by simp))

theorem valuesL2_norm_sq (s : RayleighMinSequence M) (hM : Hypersurface M) (j : ℕ) :
    ‖s.valuesL2 hM j‖ ^ 2 = 1 :=
  (surfaceL2_norm_sq hM (s.smooth j).continuous).trans (s.mass_one j)

theorem gradientsL2_norm_sq (s : RayleighMinSequence M) (hM : Hypersurface M) (j : ℕ) :
    ‖s.gradientsL2 hM j‖ ^ 2 = dirichletEnergy M (s.toFun j) :=
  surfaceGradientL2_norm_sq hM ((s.smooth j).of_le (by simp))

theorem inner_valuesL2_one (s : RayleighMinSequence M) (hM : Hypersurface M) (j : ℕ) :
    ⟪s.valuesL2 hM j, surfaceOneL2 hM⟫_ℝ = 0 :=
  (inner_surfaceL2_one hM (s.smooth j).continuous).trans (s.mean_zero j)

private theorem sum_mean_zero (s : RayleighMinSequence M) (hM : Hypersurface M) (i j : ℕ) :
    (∫ x, s.toFun i x + s.toFun j x ∂surfaceMeasure M) = 0 := by
  rw [integral_add (integrable_surface_of_continuous hM (s.smooth i).continuous)
    (integrable_surface_of_continuous hM (s.smooth j).continuous), s.mean_zero, s.mean_zero, add_zero]

/-- For a normalized minimizing sequence, the Rayleigh lower bound for sums and the
parallelogram identities control the gradient distance by the scalar distance
and the two energy excesses. -/
theorem gradient_distance_sq_le (s : RayleighMinSequence M) (hM : Hypersurface M) (i j : ℕ) :
    ‖s.gradientsL2 hM i - s.gradientsL2 hM j‖ ^ 2 ≤
      2 * (dirichletEnergy M (s.toFun i) - firstRayleighValue M) +
      2 * (dirichletEnergy M (s.toFun j) - firstRayleighValue M) +
      firstRayleighValue M * ‖s.valuesL2 hM i - s.valuesL2 hM j‖ ^ 2 := by
  have hsum : firstRayleighValue M * ‖s.valuesL2 hM i + s.valuesL2 hM j‖ ^ 2 ≤
      ‖s.gradientsL2 hM i + s.gradientsL2 hM j‖ ^ 2 := by
    have hf : ContDiff ℝ 1 (s.toFun i) := (s.smooth i).of_le (by simp)
    have hg : ContDiff ℝ 1 (s.toFun j) := (s.smooth j).of_le (by simp)
    have h1 : s.valuesL2 hM i + s.valuesL2 hM j =
        surfaceL2 hM (fun x => s.toFun i x + s.toFun j x)
          ((s.smooth i).continuous.add (s.smooth j).continuous) :=
      (surfaceL2_add hM (s.smooth i).continuous (s.smooth j).continuous).symm
    have h2 : s.gradientsL2 hM i + s.gradientsL2 hM j =
        surfaceGradientL2 hM (fun x => s.toFun i x + s.toFun j x) (hf.add hg) :=
      (surfaceGradientL2_add hM hf hg).symm
    rw [h1, h2, surfaceL2_norm_sq, surfaceGradientL2_norm_sq]
    exact firstRayleighValue_mul_surfaceMass_le ((s.smooth i).add (s.smooth j)) (s.sum_mean_zero hM i j)
  have hp := parallelogram_law_with_norm ℝ (s.valuesL2 hM i) (s.valuesL2 hM j)
  rw [s.valuesL2_norm_sq, s.valuesL2_norm_sq] at hp
  have hscalar : ‖s.valuesL2 hM i + s.valuesL2 hM j‖ ^ 2 =
      4 - ‖s.valuesL2 hM i - s.valuesL2 hM j‖ ^ 2 := by linarith only [hp]
  have hg := parallelogram_law_with_norm ℝ (s.gradientsL2 hM i) (s.gradientsL2 hM j)
  rw [s.gradientsL2_norm_sq, s.gradientsL2_norm_sq] at hg
  calc
    _ = 2 * (dirichletEnergy M (s.toFun i) + dirichletEnergy M (s.toFun j)) -
        ‖s.gradientsL2 hM i + s.gradientsL2 hM j‖ ^ 2 := by linarith only [hg]
    _ ≤ 2 * (dirichletEnergy M (s.toFun i) + dirichletEnergy M (s.toFun j)) -
        firstRayleighValue M * ‖s.valuesL2 hM i + s.valuesL2 hM j‖ ^ 2 :=
      sub_le_sub_left hsum _
    _ = _ := by rw [hscalar]; ring

/-- A scalar (L^2)-Cauchy normalized minimizing sequence also has (L^2)-Cauchy gradients. -/
theorem cauchySeq_gradientsL2 (s : RayleighMinSequence M) (hM : Hypersurface M)
    (hC : CauchySeq (s.valuesL2 hM)) : CauchySeq (s.gradientsL2 hM) := by
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop.2 fun N => eventually_atTop.2 ⟨(N, 0), fun _ hp => hp.1⟩
  have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_atTop.2 fun N => eventually_atTop.2 ⟨(0, N), fun _ hp => hp.2⟩
  have hi := (s.energy_tendsto.comp hfst).sub (tendsto_const_nhds (x := firstRayleighValue M))
  have hj := (s.energy_tendsto.comp hsnd).sub (tendsto_const_nhds (x := firstRayleighValue M))
  have hnorm := (cauchySeq_iff_tendsto_dist_atTop_0.mp hC).pow 2
  have hf : Tendsto (fun p : ℕ × ℕ => ‖s.valuesL2 hM p.1 - s.valuesL2 hM p.2‖ ^ 2)
      atTop (𝓝 0) := by simpa [dist_eq_norm] using hnorm
  have hrhs : Tendsto (fun p : ℕ × ℕ =>
      2 * (dirichletEnergy M (s.toFun p.1) - firstRayleighValue M) +
      2 * (dirichletEnergy M (s.toFun p.2) - firstRayleighValue M) +
      firstRayleighValue M * ‖s.valuesL2 hM p.1 - s.valuesL2 hM p.2‖ ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, mul_zero, add_zero] using
      ((hi.const_mul 2).add (hj.const_mul 2)).add (hf.const_mul (firstRayleighValue M))
  have hsq : Tendsto (fun p : ℕ × ℕ => ‖s.gradientsL2 hM p.1 - s.gradientsL2 hM p.2‖ ^ 2)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ => sq_nonneg _) (fun p => s.gradient_distance_sq_le hM p.1 p.2)
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  have hroot : Tendsto (fun p : ℕ × ℕ => Real.sqrt
      (‖s.gradientsL2 hM p.1 - s.gradientsL2 hM p.2‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_zero] at hroot
  exact hroot.congr fun p => by rw [Real.sqrt_sq (norm_nonneg _), dist_eq_norm]

end RayleighMinSequence

end YauGap
