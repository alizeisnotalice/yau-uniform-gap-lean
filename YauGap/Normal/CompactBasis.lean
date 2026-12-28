module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

/-! # Positive compact operators and their inverse frequencies -/

@[expose] public noncomputable section

open scoped InnerProductSpace Topology
open Filter Set

namespace YauGap.Normal

structure PositiveCompact (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] where
  op : H →L[ℝ] H
  compact : IsCompactOperator op
  symmetric : op.IsSymmetric
  positive : ∀ x, x ≠ 0 → 0 < ⟪x, op x⟫_ℝ

namespace PositiveCompact

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem injective (T : PositiveCompact H) : Function.Injective T.op := by
  intro x y h
  by_contra hne
  have hpos := T.positive _ (sub_ne_zero.mpr hne)
  rw [map_sub,h,sub_self,inner_zero_right] at hpos
  exact lt_irrefl _ hpos

theorem eigenvalue_pos (T : PositiveCompact H) {ρ : ℝ} {x : H}
    (hx : x ≠ 0) (hρ : T.op x = ρ • x) : 0 < ρ := by
  have h := T.positive x hx
  rw [hρ, real_inner_smul_right x x ρ, real_inner_self_eq_norm_sq] at h
  exact (mul_pos_iff_of_pos_right (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))).mp h

/-- The operator eigenspace at a specified real value. -/
abbrev eigenspace (T : PositiveCompact H) (ρ : ℝ) : Submodule ℝ (H) :=
  Module.End.eigenspace (T.op).toLinearMap ρ

theorem eigenspace_zero_eq_bot (T : PositiveCompact H) : eigenspace T 0 = ⊥ := by
  rw [eigenspace, Module.End.eigenspace_zero]
  exact LinearMap.ker_eq_bot.mpr (injective T)

instance eigenspace_finiteDimensional (T : PositiveCompact H) (ρ : ℝ) :
    FiniteDimensional ℝ (eigenspace T ρ) := by
  by_cases h : ρ = 0
  · subst ρ
    rw [eigenspace_zero_eq_bot]
    infer_instance
  · exact ContinuousLinearMap.finite_dimensional_eigenspace (T.compact) ρ h

set_option maxHeartbeats 900000 in
theorem iSup_eigenspaces_orthogonal_eq_bot (T : PositiveCompact H) :
    (⨆ ρ, eigenspace T ρ)ᗮ = ⊥ :=
  ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot (T.compact)
    (T.symmetric)

theorem iSup_eigenspaces_dense (T : PositiveCompact H) :
    (⨆ ρ, eigenspace T ρ).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, iSup_eigenspaces_orthogonal_eq_bot,
    Submodule.bot_orthogonal_eq_top]

/-- The spectral index retains each eigenvalue and an index within its finite-dimensional
eigenspace. The fiber over zero has no elements. -/
abbrev SpectralIndex (T : PositiveCompact H) :=
  Σ ρ : ℝ, Fin (Module.finrank ℝ (eigenspace T ρ))

/-- A choice of orthonormal coordinates in each finite-dimensional eigenspace. -/
def eigenBasisAt (T : PositiveCompact H) (ρ : ℝ) :
    OrthonormalBasis (Fin (Module.finrank ℝ (eigenspace T ρ))) ℝ (eigenspace T ρ) :=
  stdOrthonormalBasis ℝ (eigenspace T ρ)

/-- The family of eigenvectors obtained from the eigenspace bases. -/
def spectralVector (T : PositiveCompact H) (i : SpectralIndex T) : H :=
  (eigenBasisAt T i.1 i.2).val

set_option maxHeartbeats 900000 in
theorem orthonormal_spectralVector (T : PositiveCompact H) :
    Orthonormal ℝ (spectralVector T) :=
  (T.symmetric).orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
    (fun ρ => (eigenBasisAt T ρ).orthonormal)

theorem eigenspace_le_span_spectralVector (T : PositiveCompact H) (ρ : ℝ) :
    eigenspace T ρ ≤ Submodule.span ℝ (range (spectralVector T)) := by
  let K := eigenspace T ρ
  have h := (eigenBasisAt T ρ).toBasis.span_eq
  have hmap : Submodule.map K.subtype (Submodule.span ℝ (range (eigenBasisAt T ρ))) = K := by
    rw [show Submodule.span ℝ (range (eigenBasisAt T ρ)) = ⊤ from h,
      Submodule.map_top, Submodule.range_subtype]
  change K ≤ _
  rw [← hmap, Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact ⟨⟨ρ, i⟩, rfl⟩

theorem spectralVector_span_orthogonal_eq_bot (T : PositiveCompact H) :
    (Submodule.span ℝ (range (spectralVector T)))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  exact (Submodule.orthogonal_le (iSup_le (eigenspace_le_span_spectralVector T))).trans
    (le_of_eq (iSup_eigenspaces_orthogonal_eq_bot T))

/-- A complete Hilbert basis of eigenvectors. -/
def spectralBasis (T : PositiveCompact H) :
    HilbertBasis (SpectralIndex T) ℝ (H) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_spectralVector T)
    (spectralVector_span_orthogonal_eq_bot T)

theorem spectralBasis_apply (T : PositiveCompact H) (i : SpectralIndex T) :
    spectralBasis T i = spectralVector T i :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_spectralVector T)
    (spectralVector_span_orthogonal_eq_bot T)) i

theorem op_spectralBasis (T : PositiveCompact H) (i : SpectralIndex T) :
    T.op (spectralBasis T i) = i.1 • spectralBasis T i := by
  rw [spectralBasis_apply]
  exact Module.End.mem_eigenspace_iff.mp (eigenBasisAt T i.1 i.2).property

theorem spectralValue_pos (T : PositiveCompact H) (i : SpectralIndex T) : 0 < i.1 :=
  T.eigenvalue_pos ((spectralBasis T).orthonormal.ne_zero i) (op_spectralBasis T i)

/-- The operator acts by multiplying each Hilbert basis coefficient by its eigenvalue. -/
theorem hasSum_spectral (T : PositiveCompact H) (x : H) :
    HasSum (fun i : SpectralIndex T =>
      ((spectralBasis T).repr x i * i.1) • spectralBasis T i) (T.op x) := by
  have h := (T.op).hasSum ((spectralBasis T).hasSum_repr x)
  simpa only [Function.comp_apply, map_smul, op_spectralBasis, smul_smul] using h

private theorem spectral_image_dist_sq (T : PositiveCompact H) {i j : SpectralIndex T}
    (hij : i ≠ j) :
    dist (T.op (spectralBasis T i)) (T.op (spectralBasis T j)) ^ 2 = i.1 ^ 2 + j.1 ^ 2 := by
  let b := spectralBasis T
  have ho : ⟪b i, b j⟫_ℝ = 0 := b.orthonormal.2 hij
  rw [op_spectralBasis, op_spectralBasis, dist_eq_norm, norm_sub_sq_real,
    real_inner_smul_left (b i) (j.1 • b j), real_inner_smul_right (b i) (b j),
    ho, mul_zero, mul_zero, mul_zero, sub_zero, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, b.orthonormal.1, b.orthonormal.1, mul_one, mul_one,
    sq_abs, sq_abs]

private theorem spectral_image_dist_ge (T : PositiveCompact H) {i j : SpectralIndex T}
    (hij : i ≠ j) {ε : ℝ} (hε : 0 < ε) (hi : ε ≤ i.1) :
    ε ≤ dist (T.op (spectralBasis T i)) (T.op (spectralBasis T j)) := by
  by_contra! h
  have hlt := pow_lt_pow_left₀ h dist_nonneg (by decide : 2 ≠ 0)
  rw [spectral_image_dist_sq T hij] at hlt
  have hh := pow_le_pow_left₀ hε.le hi 2
  nlinarith only [hlt, hh, sq_nonneg j.1]

/-- There are finitely many Hilbert basis modes with operator eigenvalue at least any
prescribed positive threshold. -/
theorem finite_spectral_indices_above (T : PositiveCompact H) {ε : ℝ} (hε : 0 < ε) :
    Set.Finite {i : SpectralIndex T | ε ≤ i.1} := by
  classical
  let I := {i : SpectralIndex T | ε ≤ i.1}
  let b := spectralBasis T
  let K := closure ((T.op) '' Metric.closedBall 0 1)
  have hK : IsCompact K :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall (T.op).toLinearMap
      (show 0 < (1 : ℝ) by norm_num)).mp (T.compact)
  have hball (i : SpectralIndex T) : b i ∈ Metric.closedBall (0 : H) 1 := by
    show dist (b i) 0 ≤ 1
    rw [dist_zero_right, b.orthonormal.1]
  obtain ⟨Z, hT, hCov⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε / 3) (by positivity)
  have hChoice (i : I) : ∃ c : Z, dist (T.op (b i.val)) c.val < ε / 3 := by
    have h : T.op (b i.val) ∈ ⋃ c ∈ Z, Metric.ball c (ε / 3) :=
      hCov (subset_closure ⟨b i.val, hball i.val, rfl⟩)
    obtain ⟨c, hc⟩ := mem_iUnion.mp h
    obtain ⟨hcT, hcB⟩ := mem_iUnion.mp hc
    exact ⟨⟨c, hcT⟩, hcB⟩
  choose c hc using hChoice
  have hi : Function.Injective c := by
    intro i j heq
    by_contra hij
    have hsep : ε ≤ dist (T.op (b i.val)) (T.op (b j.val)) :=
      spectral_image_dist_ge T (Subtype.val_injective.ne hij) hε i.property
    have h1 := hc i
    have h2 := hc j
    rw [← heq, dist_comm] at h2
    have htri := dist_triangle (T.op (b i.val)) (c i).val (T.op (b j.val))
    linarith only [hε, hsep, h1, h2, htri]
  let : Finite Z := Set.finite_coe_iff.mpr hT
  exact Set.finite_coe_iff.mp (Finite.of_injective c hi)

/-- The set of modes below any finite inverse spectral threshold is finite. -/
theorem finite_frequencies_below (T : PositiveCompact H) (B : ℝ) :
    Set.Finite {i : SpectralIndex T | i.1⁻¹ ≤ B} := by
  let C := max B 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  apply (finite_spectral_indices_above T (one_div_pos.mpr hC)).subset
  intro i hi
  have hC' : i.1⁻¹ ≤ C := by
    change i.1⁻¹ ≤ B at hi
    dsimp only [C]
    linarith [le_max_left B 0]
  have hi' := mul_le_mul_of_nonneg_right hC' (spectralValue_pos T i).le
  rw [inv_mul_cancel₀ (spectralValue_pos T i).ne'] at hi'
  exact (div_le_iff₀ hC).mpr (by simpa only [mul_comm] using hi')

/-- Countability of the complete spectral family follows from compactness and
strict positivity of the operator eigenvalues. -/
theorem countable_spectralIndex (T : PositiveCompact H) : Countable (SpectralIndex T) := by
  let A (k : ℕ) := {i : SpectralIndex T | 1 / ((k : ℝ) + 1) ≤ i.1}
  have hA (k : ℕ) : (A k).Countable :=
    (finite_spectral_indices_above T (by positivity)).countable
  have hAll : (⋃ k, A k) = (univ : Set (SpectralIndex T)) := by
    apply eq_univ_of_forall
    intro i
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
      (spectralValue_pos T i)
    obtain ⟨k, hk⟩ := ht.exists
    exact mem_iUnion.mpr ⟨k, hk.le⟩
  exact countable_univ_iff.mp (hAll ▸ countable_iUnion hA)

end PositiveCompact

end YauGap.Normal
