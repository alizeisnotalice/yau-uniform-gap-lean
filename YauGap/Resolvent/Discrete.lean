module

public import YauGap.Resolvent.Spectrum
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public noncomputable section

open scoped InnerProductSpace Topology
open Filter MeasureTheory Set

namespace YauGap.Resolvent

variable {n : ℕ} {M : Set (E (n + 2))}

private theorem spectral_image_dist_sq (hM : Hypersurface M) {i j : SpectralIndex hM}
    (hij : i ≠ j) :
    dist (R hM (spectralBasis hM i)) (R hM (spectralBasis hM j)) ^ 2 = i.1 ^ 2 + j.1 ^ 2 := by
  let b := spectralBasis hM
  have ho : ⟪b i, b j⟫_ℝ = 0 := b.orthonormal.2 hij
  rw [R_spectralBasis, R_spectralBasis, dist_eq_norm, norm_sub_sq_real,
    real_inner_smul_left (b i) (j.1 • b j), real_inner_smul_right (b i) (b j),
    ho, mul_zero, mul_zero, mul_zero, sub_zero, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, b.orthonormal.1, b.orthonormal.1, mul_one, mul_one,
    sq_abs, sq_abs]

private theorem spectral_image_dist_ge (hM : Hypersurface M) {i j : SpectralIndex hM}
    (hij : i ≠ j) {ε : ℝ} (hε : 0 < ε) (hi : ε ≤ i.1) :
    ε ≤ dist (R hM (spectralBasis hM i)) (R hM (spectralBasis hM j)) := by
  by_contra! h
  have hlt := pow_lt_pow_left₀ h dist_nonneg (by decide : 2 ≠ 0)
  rw [spectral_image_dist_sq hM hij] at hlt
  have hh := pow_le_pow_left₀ hε.le hi 2
  nlinarith only [hlt, hh, sq_nonneg j.1]

/-- There are finitely many Hilbert basis modes with resolvent eigenvalue at least any
prescribed positive threshold. -/
theorem finite_spectral_indices_above (hM : Hypersurface M) {ε : ℝ} (hε : 0 < ε) :
    Set.Finite {i : SpectralIndex hM | ε ≤ i.1} := by
  classical
  let I := {i : SpectralIndex hM | ε ≤ i.1}
  let b := spectralBasis hM
  let K := closure ((R hM) '' Metric.closedBall 0 1)
  have hK : IsCompact K :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall (R hM).toLinearMap
      (show 0 < (1 : ℝ) by norm_num)).mp (isCompactOperator_R hM)
  have hball (i : SpectralIndex hM) : b i ∈ Metric.closedBall (0 : scalarClosure hM) 1 := by
    show dist (b i) 0 ≤ 1
    rw [dist_zero_right, b.orthonormal.1]
  obtain ⟨T, hT, hCov⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε / 3) (by positivity)
  have hChoice (i : I) : ∃ c : T, dist (R hM (b i.val)) c.val < ε / 3 := by
    have h : R hM (b i.val) ∈ ⋃ c ∈ T, Metric.ball c (ε / 3) :=
      hCov (subset_closure ⟨b i.val, hball i.val, rfl⟩)
    obtain ⟨c, hc⟩ := mem_iUnion.mp h
    obtain ⟨hcT, hcB⟩ := mem_iUnion.mp hc
    exact ⟨⟨c, hcT⟩, hcB⟩
  choose c hc using hChoice
  have hi : Function.Injective c := by
    intro i j heq
    by_contra hij
    have hsep : ε ≤ dist (R hM (b i.val)) (R hM (b j.val)) :=
      spectral_image_dist_ge hM (Subtype.val_injective.ne hij) hε i.property
    have h1 := hc i
    have h2 := hc j
    rw [← heq, dist_comm] at h2
    have htri := dist_triangle (R hM (b i.val)) (c i).val (R hM (b j.val))
    linarith only [hε, hsep, h1, h2, htri]
  let : Finite T := Set.finite_coe_iff.mpr hT
  exact Set.finite_coe_iff.mp (Finite.of_injective c hi)

/-- The set of modes below any finite weak spectral threshold is finite. -/
theorem finite_weak_indices_below (hM : Hypersurface M) (B : ℝ) :
    Set.Finite {i : SpectralIndex hM | i.1⁻¹ - 1 ≤ B} := by
  let C := max B 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  apply (finite_spectral_indices_above hM (one_div_pos.mpr hC)).subset
  intro i hi
  have hC' : i.1⁻¹ ≤ C := by
    change i.1⁻¹ - 1 ≤ B at hi
    dsimp only [C]
    linarith [le_max_left B 0]
  have hi' := mul_le_mul_of_nonneg_right hC' (spectralValue_pos hM i).le
  rw [inv_mul_cancel₀ (spectralValue_pos hM i).ne'] at hi'
  exact (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hi')

/-- Countability of the complete weak spectral family follows from compactness and
strict positivity of the resolvent eigenvalues. -/
theorem countable_spectralIndex (hM : Hypersurface M) : Countable (SpectralIndex hM) := by
  let A (k : ℕ) := {i : SpectralIndex hM | 1 / ((k : ℝ) + 1) ≤ i.1}
  have hA (k : ℕ) : (A k).Countable :=
    (finite_spectral_indices_above hM (by positivity)).countable
  have hAll : (⋃ k, A k) = (univ : Set (SpectralIndex hM)) := by
    apply eq_univ_of_forall
    intro i
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
      (spectralValue_pos hM i)
    obtain ⟨k, hk⟩ := ht.exists
    exact mem_iUnion.mpr ⟨k, hk.le⟩
  exact countable_univ_iff.mp (hAll ▸ countable_iUnion hA)

end YauGap.Resolvent
