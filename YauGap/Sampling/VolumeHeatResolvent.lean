module

public import YauGap.Sampling.VolumePositiveGraph
public import YauGap.Sampling.VolumeSpectralHeat

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory YauGap.Resolvent
open scoped ENNReal InnerProductSpace

variable {n : ℕ} {M : Set (E (n + 2))}

private theorem volumeHeatResolvent_denom_lower {t ρ : ℝ} (ht : 0 < t)
    (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) : min 1 t ≤ t + (1 - t) * ρ := by
  calc
    min 1 t = (min 1 t) * (1 - ρ) + (min 1 t) * ρ := by ring
    _ ≤ t * (1 - ρ) + 1 * ρ :=
      add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hρ₁))
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hρ)
    _ = _ := by ring

/-- The positive-scale resolvent is a contraction diagonal in the
actual graph-resolvent spectrum. -/
noncomputable def volumeSurfaceHeatResolvent (hM : Hypersurface M) (t : ℝ) (ht : 0 ≤ t) :
    ScalarL2 M →L[ℝ] ScalarL2 M :=
  let e := fullSpectralBasis hM
  let a (i : SpectralIndex hM) := (1 + t * (i.1⁻¹ - 1))⁻¹
  let P := volumeHeatMultiplier a (fun i => by
    have h₁ : 1 ≤ 1 + t * (i.1⁻¹ - 1) := le_add_of_nonneg_right
      (mul_nonneg ht (volumeHeatMode_nonneg hM i))
    rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h₁))]
    exact inv_le_one_of_one_le₀ h₁)
  e.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (P.comp e.repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem volumeSurfaceHeatResolvent_repr (hM : Hypersurface M) (t : ℝ) (ht : 0 ≤ t)
    (u : ScalarL2 M) (i : SpectralIndex hM) :
    (fullSpectralBasis hM).repr (volumeSurfaceHeatResolvent hM t ht u) i =
      (1 + t * (i.1⁻¹ - 1))⁻¹ * (fullSpectralBasis hM).repr u i := by
  simp only [volumeSurfaceHeatResolvent, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply, volumeHeatMultiplier_apply]

/-- The spectral resolvent admits a graph lift solving the exact
variational equation for this positive scale. -/
theorem exists_volumeSurfaceHeatResolvent_variational (hM : Hypersurface M) (t : ℝ) (ht : 0 < t)
    (u : ScalarL2 M) : ∃ p : graphClosure hM, Jambient hM p = volumeSurfaceHeatResolvent hM t ht.le u ∧
      ∀ q : graphClosure hM, ⟪Jambient hM p, Jambient hM q⟫_ℝ +
        t * ⟪p.val.snd, q.val.snd⟫_ℝ = ⟪u, Jambient hM q⟫_ℝ := by
  let e := fullSpectralBasis hM
  let B := volumeGraphBasis hM
  let d (i : SpectralIndex hM) := t + (1 - t) * i.1
  let a (i : SpectralIndex hM) := Real.sqrt i.1 / d i * e.repr u i
  have h_min : 0 < min 1 t := lt_min zero_lt_one ht
  have hρ (i : SpectralIndex hM) := spectralValue_pos hM i
  have h₁ (i : SpectralIndex hM) := spectralValue_le_one hM i
  have hd (i : SpectralIndex hM) : min 1 t ≤ d i :=
    volumeHeatResolvent_denom_lower ht (hρ i).le (h₁ i)
  have hd₀ (i : SpectralIndex hM) : 0 < d i := h_min.trans_le (hd i)
  have h_bound (i : SpectralIndex hM) : Real.sqrt i.1 / d i ≤ (min 1 t)⁻¹ := by
    have h_s : Real.sqrt i.1 ≤ 1 := (Real.sqrt_le_left zero_le_one).2 (by simpa using h₁ i)
    calc
      _ ≤ 1 / d i := div_le_div_of_nonneg_right h_s (hd₀ i).le
      _ ≤ _ := by simpa only [one_div] using one_div_le_one_div_of_le h_min (hd i)
  have h_a : Memℓp a (2 : ℝ≥0∞) := by
    apply ((e.repr u).memℓp.const_smul (min 1 t)⁻¹).mono'
    intro i
    change ‖(Real.sqrt i.1 / d i) * e.repr u i‖ ≤ ‖(min 1 t)⁻¹ * e.repr u i‖
    rw [norm_mul, norm_mul, Real.norm_eq_abs (Real.sqrt i.1 / d i), Real.norm_eq_abs ((min 1 t)⁻¹),
      abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (hd₀ i).le), abs_of_nonneg (inv_nonneg.mpr h_min.le)]
    exact mul_le_mul_of_nonneg_right (h_bound i) (norm_nonneg _)
  let v : lp (fun _ : SpectralIndex hM => ℝ) 2 := ⟨a, h_a⟩
  let p := B.repr.symm v
  have h_p (i : SpectralIndex hM) : B.repr p i = a i :=
    congrArg (fun x : lp (fun _ : SpectralIndex hM => ℝ) 2 => x i) (B.repr.apply_symm_apply v)
  have h_recover (q : graphClosure hM) (i : SpectralIndex hM) :
      e.repr (Jambient hM q) i = Real.sqrt i.1 * B.repr q i := by
    change _ = _ * (volumeGraphBasis hM).repr q i
    rw [volumeGraphBasis_repr, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 (hρ i)).ne', one_mul]
  have h_scalar (i : SpectralIndex hM) :
      e.repr (Jambient hM p) i = i.1 / d i * e.repr u i := by
    rw [h_recover, h_p]
    dsimp only [a]
    rw [← mul_assoc, ← mul_div_assoc, ← pow_two, Real.sq_sqrt (hρ i).le]
  refine ⟨p, ?_, ?_⟩
  · apply e.repr.injective
    apply lp.ext
    funext i
    change e.repr (Jambient hM p) i = (fullSpectralBasis hM).repr
      (volumeSurfaceHeatResolvent hM t ht.le u) i
    rw [h_scalar, volumeSurfaceHeatResolvent_repr]
    congr 1
    have hden : 1 + t * (i.1⁻¹ - 1) = d i / i.1 := by
      dsimp [d]
      field_simp [(hρ i).ne']
      <;> ring
    rw [hden, inv_div]
  · intro q
    have h_g := (B.hasSum_inner_mul_inner p q).mul_left t
    have h_s := (e.hasSum_inner_mul_inner (Jambient hM p) (Jambient hM q)).mul_left (1 - t)
    have h_u := e.hasSum_inner_mul_inner u (Jambient hM q)
    have h_sum : t * ⟪p, q⟫_ℝ + (1 - t) * ⟪Jambient hM p, Jambient hM q⟫_ℝ =
        ⟪u, Jambient hM q⟫_ℝ := by
      apply (h_g.add h_s).unique
      convert h_u using 1
      funext i
      change t * (⟪p, B i⟫_ℝ * ⟪B i, q⟫_ℝ) +
        (1 - t) * (⟪Jambient hM p, e i⟫_ℝ * ⟪e i, Jambient hM q⟫_ℝ) =
          ⟪u, e i⟫_ℝ * ⟪e i, Jambient hM q⟫_ℝ
      rw [real_inner_comm (B i) p, real_inner_comm (e i) (Jambient hM p), real_inner_comm (e i) u]
      simp only [← B.repr_apply_apply, ← e.repr_apply_apply]
      rw [h_p, h_scalar]
      change t * (a i * (volumeGraphBasis hM).repr q i) +
        (1 - t) * ((i.1 / d i * e.repr u i) * e.repr (Jambient hM q) i) =
          e.repr u i * e.repr (Jambient hM q) i
      rw [volumeGraphBasis_repr]
      dsimp only [a, e]
      field_simp [(Real.sqrt_pos.2 (hρ i)).ne', (hd₀ i).ne'] <;> dsimp only [d] <;> ring
    have h_G := graph_inner hM p q
    change ⟪p, q⟫_ℝ = ⟪Jambient hM p, Jambient hM q⟫_ℝ + ⟪p.val.snd, q.val.snd⟫_ℝ at h_G
    rw [h_G] at h_sum
    linarith only [h_sum]

/-- Positivity for every positive-scale diagonal resolvent. -/
theorem volumeSurfaceHeatResolvent_nonneg (hM : Hypersurface M) (t : ℝ) (ht : 0 < t)
    (u : ScalarL2 M) (h_u : ∀ᵐ x ∂surfaceMeasure M, 0 ≤ u x) :
    ∀ᵐ x ∂surfaceMeasure M, 0 ≤ (volumeSurfaceHeatResolvent hM t ht.le u) x := by
  obtain ⟨p, hp, h_test⟩ := exists_volumeSurfaceHeatResolvent_variational hM t ht u
  rw [← hp]
  exact volumeVariationalResolvent_nonneg hM t ht u h_u p h_test

end YauGap.Sampling
