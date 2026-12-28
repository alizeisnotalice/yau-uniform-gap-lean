module

public import YauGap.Intrinsic.Cutoff

/-! # Quantitative high-frequency loss and low-frequency residual -/

@[expose] public noncomputable section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory
open Filter MeasureTheory Set

namespace YauGap.Intrinsic

open Resolvent

variable {n : ℕ} {M : Set (E (n+2))} (hM : Hypersurface M) (hn : 0 < n)

/-- The spectral cutoff viewed in the Hilbert graph of the tangential gradient. -/
def bandGraph (B : ℝ) (p : graphClosure hM) : graphClosure hM :=
  smoothGraphVector hM (bandFunction hM hn B p) (bandFunction_smooth hM hn B p)

theorem coefficient_bandGraph (B : ℝ) (p : graphClosure hM) (i : SpectralIndex hM)
    [Decidable (i ∈ bandIndices hM B)] :
    graphCoefficient hM (bandGraph hM hn B p) i =
      if i ∈ bandIndices hM B then graphCoefficient hM p i else 0 :=
  coefficient_synthesize hM hn (bandIndices hM B) (graphCoefficient hM p) i

theorem modeGraph_mean_zero {i : SpectralIndex hM} (hi : 0 < eigenvalue i) :
    ⟪Jambient hM (modeGraph hM hn i), surfaceOneL2 hM⟫_ℝ = 0 := by
  have he := modeGraph_weak_ambient hM hn i (graphOne hM)
  have hzero : (graphOne hM).val.snd = 0 := surfaceGradientL2_one_eq_zero hM
  rw [hzero, inner_zero_right] at he
  change 0 = eigenvalue i * ⟪Jambient hM (modeGraph hM hn i), surfaceOneL2 hM⟫_ℝ at he
  exact (mul_eq_zero.mp he.symm).resolve_left hi.ne'

theorem bandGraph_mean_zero (B : ℝ) (p : graphClosure hM) :
    ⟪Jambient hM (bandGraph hM hn B p), surfaceOneL2 hM⟫_ℝ = 0 := by
  change ⟪surfaceL2 hM (synthesize hM hn (bandIndices hM B) (graphCoefficient hM p))
    (synthesize_smooth hM hn _ _).continuous, surfaceOneL2 hM⟫_ℝ = 0
  rw [surfaceL2_synthesize, sum_inner]
  apply Finset.sum_eq_zero
  intro i hi
  rw [real_inner_smul_left, ← Jambient_modeGraph hM hn i,
    modeGraph_mean_zero hM hn ((mem_bandIndices hM B i).mp hi).1, mul_zero]

/-- The centered intrinsic quadratic defect at the reference value `ℓ`. -/
def graphDefect (ℓ : ℝ) (p : graphClosure hM) : ℝ :=
  ‖p.val.snd‖^2 - ℓ * ‖Jambient hM p‖^2

theorem graphDefect_smoothGraphVector (ℓ : ℝ) {f : E (n+2) → ℝ} (hf : ContDiff ℝ ∞ f) :
    graphDefect hM ℓ (smoothGraphVector hM f hf) = dirichletEnergy M f - ℓ * surfaceMass M f := by
  change ‖surfaceGradientL2 hM f (hf.of_le (by simp))‖^2 -
    ℓ * ‖surfaceL2 hM f hf.continuous‖^2 = _
  rw [surfaceGradientL2_norm_sq, surfaceL2_norm_sq]

/-- Smooth realization of the subtracted high-frequency component, in both L² slots. -/
theorem graph_sub_bandGraph_smooth {f : E (n+2) → ℝ} (hf : ContDiff ℝ ∞ f) (B : ℝ) :
    let p := smoothGraphVector hM f hf
    let u := bandFunction hM hn B p
    smoothGraphVector hM (fun x => f x-u x) (hf.sub (bandFunction_smooth hM hn B p)) =
      p - bandGraph hM hn B p := by
  dsimp only
  apply Subtype.ext
  let p := smoothGraphVector hM f hf
  let u := bandFunction hM hn B p
  change smoothPair hM (fun x => f x-u x) (hf.sub (bandFunction_smooth hM hn B p)) =
    smoothPair hM f hf - smoothPair hM u (bandFunction_smooth hM hn B p)
  have h := smoothPair_add hM hf ((contDiff_const (c := (-1 : ℝ))).mul (bandFunction_smooth hM hn B p))
  rw [smoothPair_mul] at h
  simpa only [neg_one_mul, neg_one_smul, sub_eq_add_neg] using h

theorem coefficient_sub_bandGraph (B : ℝ) (p : graphClosure hM) (i : SpectralIndex hM)
    [Decidable (i ∈ bandIndices hM B)] :
    graphCoefficient hM (p-bandGraph hM hn B p) i =
      if i ∈ bandIndices hM B then 0 else graphCoefficient hM p i := by
  change ⟪fullSpectralBasis hM i, Jambient hM (p-bandGraph hM hn B p)⟫_ℝ = _
  rw [map_sub, inner_sub_right]
  change graphCoefficient hM p i - graphCoefficient hM (bandGraph hM hn B p) i = _
  rw [coefficient_bandGraph]
  split <;> simp

/-- The Laplace spectral cutoff splits the Dirichlet energy and the reference mass defect. -/
theorem graphDefect_band_split (B ℓ : ℝ) (p : graphClosure hM) :
    graphDefect hM ℓ p =
      graphDefect hM ℓ (bandGraph hM hn B p) + graphDefect hM ℓ (p-bandGraph hM hn B p) := by
  classical
  have h₁ := hasSum_graphDefect hM (bandGraph hM hn B p) ℓ
  have h₂ := hasSum_graphDefect hM (p-bandGraph hM hn B p) ℓ
  have h : HasSum (fun i => (eigenvalue i-ℓ) * (graphCoefficient hM p i)^2)
      (graphDefect hM ℓ (bandGraph hM hn B p) + graphDefect hM ℓ (p-bandGraph hM hn B p)) := by
    convert h₁.add h₂ using 1
    · funext i
      rw [coefficient_bandGraph, coefficient_sub_bandGraph]
      split <;> simp
    · rfl
  exact (hasSum_graphDefect hM p ℓ).unique h

theorem scalarMass_band_split (B : ℝ) (p : graphClosure hM) :
    ‖Jambient hM p‖^2 =
      ‖Jambient hM (bandGraph hM hn B p)‖^2 + ‖Jambient hM (p-bandGraph hM hn B p)‖^2 := by
  classical
  have h₁ := hasSum_scalarMass hM (bandGraph hM hn B p)
  have h₂ := hasSum_scalarMass hM (p-bandGraph hM hn B p)
  have h : HasSum (fun i => (graphCoefficient hM p i)^2)
      (‖Jambient hM (bandGraph hM hn B p)‖^2 + ‖Jambient hM (p-bandGraph hM hn B p)‖^2) := by
    convert h₁.add h₂ using 1
    funext i
    rw [coefficient_bandGraph, coefficient_sub_bandGraph]
    split <;> simp
  exact (hasSum_scalarMass hM p).unique h

variable (hgap : ∀ i : SpectralIndex hM, 0 < eigenvalue i → (n:ℝ)/2 ≤ eigenvalue i)

include hn hgap in
private theorem coefficient_defect_nonneg (p : graphClosure hM)
    (hp : ⟪Jambient hM p, surfaceOneL2 hM⟫_ℝ = 0) (i : SpectralIndex hM) :
    0 ≤ (eigenvalue i-(n:ℝ)/2) * (graphCoefficient hM p i)^2 := by
  by_cases hi : eigenvalue i = 0
  · rw [graphCoefficient_eq_zero_of_zero_mode hM hn hp hi]
    simp
  · exact mul_nonneg (sub_nonneg.mpr (hgap i (lt_of_le_of_ne (eigenvalue_nonneg hM i) (fun he => hi he.symm))))
      (sq_nonneg _)

include hn hgap in
theorem graphDefect_nonneg_of_modes (p : graphClosure hM)
    (hp : ⟪Jambient hM p, surfaceOneL2 hM⟫_ℝ = 0) :
    0 ≤ graphDefect hM ((n:ℝ)/2) p := by
  change 0 ≤ ‖p.val.snd‖^2 - (n:ℝ)/2 * ‖Jambient hM p‖^2
  rw [← (hasSum_graphDefect hM p ((n:ℝ)/2)).tsum_eq]
  exact tsum_nonneg (coefficient_defect_nonneg hM hn hgap p hp)

include hgap in
theorem graphDefect_band_le (B : ℝ) (p : graphClosure hM)
    (hp : ⟪Jambient hM p, surfaceOneL2 hM⟫_ℝ = 0) :
    graphDefect hM ((n:ℝ)/2) (bandGraph hM hn B p) ≤ graphDefect hM ((n:ℝ)/2) p := by
  have hmean : ⟪Jambient hM (p-bandGraph hM hn B p), surfaceOneL2 hM⟫_ℝ = 0 := by
    rw [map_sub, inner_sub_left, hp, bandGraph_mean_zero, sub_zero]
  rw [graphDefect_band_split hM hn B ((n:ℝ)/2) p]
  exact le_add_of_nonneg_right (graphDefect_nonneg_of_modes hM hn hgap _ hmean)

private theorem high_mode_ratio (x : ℝ) (hx : 3*(n:ℝ)/4 ≤ x) :
    ((n:ℝ)/4)/(1+3*(n:ℝ)/4)*(x+1) ≤ x-(n:ℝ)/2 := by
  have hden : 0 < 1+3*(n:ℝ)/4 := by positivity
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hden).mpr
  have h := mul_nonneg (by positivity : 0 ≤ 1+(n:ℝ)/2) (sub_nonneg.mpr hx)
  nlinarith only [h]

include hgap in
/-- Cutting above `3n/4` costs at most a dimension-dependent multiple of the intrinsic
defect in the sum of the squared value and gradient L² norms. -/
theorem high_frequency_graph_loss (p : graphClosure hM)
    (hp : ⟪Jambient hM p, surfaceOneL2 hM⟫_ℝ = 0) :
    ((n:ℝ)/4)/(1+3*(n:ℝ)/4)*‖p-bandGraph hM hn (3*(n:ℝ)/4) p‖^2 ≤
      graphDefect hM ((n:ℝ)/2) p := by
  classical
  let C := ((n:ℝ)/4)/(1+3*(n:ℝ)/4)
  let B := 3*(n:ℝ)/4
  let q := p-bandGraph hM hn B p
  have hcoef (i : SpectralIndex hM) : graphCoefficient hM q i =
      if i ∈ bandIndices hM B then 0 else graphCoefficient hM p i :=
    coefficient_sub_bandGraph hM hn B p i
  have hl := (hasSum_graphNorm hM q).mul_left C
  have hr := hasSum_graphDefect hM p ((n:ℝ)/2)
  change C*‖q‖^2 ≤ ‖p.val.snd‖^2 - (n:ℝ)/2*‖Jambient hM p‖^2
  rw [← hl.tsum_eq, ← hr.tsum_eq]
  apply hl.summable.tsum_le_tsum _ hr.summable
  intro i
  change C*((eigenvalue i+1)*(graphCoefficient hM q i)^2) ≤
    (eigenvalue i-(n:ℝ)/2)*(graphCoefficient hM p i)^2
  rw [hcoef]
  by_cases hi : i ∈ bandIndices hM B
  · simp only [if_pos hi, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact coefficient_defect_nonneg hM hn hgap p hp i
  · rw [if_neg hi]
    by_cases h₀ : eigenvalue i = 0
    · rw [graphCoefficient_eq_zero_of_zero_mode hM hn hp h₀]
      simp
    · have hp' := lt_of_le_of_ne (eigenvalue_nonneg hM i) (fun he => h₀ he.symm)
      have hB : B ≤ eigenvalue i := le_of_lt (not_le.mp fun hb =>
        hi ((mem_bandIndices hM B i).mpr ⟨hp',hb⟩))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (high_mode_ratio (n := n) (eigenvalue i) hB) (sq_nonneg _)

include hgap in
/-- The smooth residual on the retained band has squared L² norm at most `n/4`
times the original intrinsic defect. -/
theorem low_frequency_residual_mass (p : graphClosure hM)
    (hp : ⟪Jambient hM p, surfaceOneL2 hM⟫_ℝ = 0) :
    surfaceMass M (bandResidual hM hn (3*(n:ℝ)/4) ((n:ℝ)/2) p) ≤
      (n:ℝ)/4 * graphDefect hM ((n:ℝ)/2) p := by
  classical
  let B := 3*(n:ℝ)/4
  let ℓ := (n:ℝ)/2
  let w := bandResidual hM hn B ℓ p
  let q := smoothGraphVector hM w (bandResidual_smooth hM hn B ℓ p)
  have hcoef (i : SpectralIndex hM) : graphCoefficient hM q i =
      if i ∈ bandIndices hM B then (eigenvalue i-ℓ) * graphCoefficient hM p i else 0 :=
    coefficient_synthesize hM hn _ _ i
  change surfaceMass M w ≤ (n:ℝ)/4 * (‖p.val.snd‖^2 - ℓ * ‖Jambient hM p‖^2)
  rw [← surfaceL2_norm_sq hM (bandResidual_smooth hM hn B ℓ p).continuous]
  change ‖Jambient hM q‖^2 ≤ (n:ℝ)/4 * (‖p.val.snd‖^2 - ℓ * ‖Jambient hM p‖^2)
  have hl := hasSum_scalarMass hM q
  have hr := (hasSum_graphDefect hM p ℓ).mul_left ((n:ℝ)/4)
  rw [← hl.tsum_eq, ← hr.tsum_eq]
  apply hl.summable.tsum_le_tsum _ hr.summable
  intro i
  change (graphCoefficient hM q i)^2 ≤ (n:ℝ)/4*((eigenvalue i-ℓ)*(graphCoefficient hM p i)^2)
  rw [hcoef]
  by_cases hi : i ∈ bandIndices hM B
  · rw [if_pos hi]
    have hb := (mem_bandIndices hM B i).mp hi
    have hL : 0 ≤ eigenvalue i-ℓ := sub_nonneg.mpr (hgap i hb.1)
    calc
      ((eigenvalue i-ℓ)*graphCoefficient hM p i)^2 =
          (eigenvalue i-ℓ)*((eigenvalue i-ℓ)*(graphCoefficient hM p i)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [ℓ]; dsimp [B] at hb; linarith [hb.2])
        (mul_nonneg hL (sq_nonneg _))
  · simp only [if_neg hi, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (coefficient_defect_nonneg hM hn hgap p hp i)

end YauGap.Intrinsic
