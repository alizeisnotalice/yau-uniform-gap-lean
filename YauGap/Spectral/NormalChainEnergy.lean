module

public import YauGap.Spectral.Quadratic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Filter
open scoped Topology InnerProductSpace

namespace YauGap.Spectral

section Bilinear

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Cauchy--Schwarz in the nonnegative centered form, including vectors of
zero defect. -/
theorem normal_chain_defect_cauchy
    (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (hSymm : ∀ u v, B u v = B v u)
    (hB : ∀ u, 0 ≤ B u u) (u v : H) :
    |B u v| ≤ Real.sqrt (B u u) * Real.sqrt (B v v) := by
  have hPoly (t : ℝ) :
      0 ≤ B u u + 2 * t * B u v + t^2 * B v v := by
    have h := defect_nonneg B hB (u + t • v)
    rw [defect_add B hSymm, defect_smul] at h
    simp only [defect, map_smul, smul_eq_mul, mul_assoc] at h ⊢
    linarith
  have hSq : (B u v)^2 ≤ B u u * B v v := by
    rcases (hB v).eq_or_lt with h0 | hv
    · by_cases hc : B u v = 0
      · simp [hc, ← h0]
      · have hpoly := hPoly (-(B u u + 1) / (2 * B u v))
        rw [← h0, mul_zero, add_zero] at hpoly
        have heq : 2 * (-(B u u + 1) / (2 * B u v)) * B u v = -(B u u + 1) := by
          field_simp [hc]
        rw [heq] at hpoly
        linarith
    · have hpoly := hPoly (-(B u v) / B v v)
      have hterm : B u u + 2 * (-(B u v) / B v v) * B u v +
          (-(B u v) / B v v)^2 * B v v = B u u - (B u v)^2 / B v v := by
        field_simp [hv.ne']
        ring
      rw [hterm, sub_nonneg] at hpoly
      exact (div_le_iff₀ hv).mp hpoly
  rw [← Real.sqrt_mul (hB u)]
  exact Real.le_sqrt_of_sq_le (by rwa [sq_abs])

/-- A small centered defect makes the cross term vanish against a trace
with uniformly bounded centered defect. -/
theorem normal_chain_defect_cross_limit
    {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    (B : ∀ i, V i →ₗ[ℝ] V i →ₗ[ℝ] ℝ)
    (hSymm : ∀ i u v, B i u v = B i v u) (hB : ∀ i u, 0 ≤ B i u u)
    (u v : ∀ i, V i) (C : ℝ)
    (hu : Tendsto (fun i => B i (u i) (u i)) atTop (𝓝 0))
    (hv : ∀ i, B i (v i) (v i) ≤ C) :
    Tendsto (fun i => B i (u i) (v i)) atTop (𝓝 0) := by
  have hS := (Real.continuous_sqrt.tendsto 0).comp hu
  have hUpper : Tendsto (fun i => Real.sqrt (B i (u i) (u i)) * Real.sqrt C) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, zero_mul] using hS.mul tendsto_const_nhds
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hUpper
  rw [Real.norm_eq_abs]
  exact (normal_chain_defect_cauchy (B i) (hSymm i) (hB i) (u i) (v i)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hv i)) (Real.sqrt_nonneg _))

/-- The regular Hessian norm of a scaled extension tends to zero once its
exact Reilly cross identity is available. -/
theorem normal_chain_regular_hessian_limit {T : Type*} [NormedAddCommGroup T]
    {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    (B : ∀ i, V i →ₗ[ℝ] V i →ₗ[ℝ] ℝ)
    (hSymm : ∀ i u v, B i u v = B i v u) (hB : ∀ i u, 0 ≤ B i u u)
    (u v : ∀ i, V i) (K : ℝ) (S : ℕ → T)
    (hu : Tendsto (fun i => B i (u i) (u i)) atTop (𝓝 0))
    (hv : ∀ i, B i (v i) (v i) ≤ K)
    (hReilly : ∀ i, ‖S i‖^2 = 2 * B i (u i) (v i)) :
    Tendsto S atTop (𝓝 0) := by
  have hCross := normal_chain_defect_cross_limit B hSymm hB u v K hu hv
  have hSq : Tendsto (fun i => ‖S i‖^2) atTop (𝓝 0) := by
    simp_rw [hReilly]
    simpa only [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul hCross
  have hNorm := (Real.continuous_sqrt.tendsto 0).comp hSq
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hNorm

end Bilinear

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A strongly convergent factor can be paired with a bounded weakly
convergent factor in the genuine real Hilbert inner product. -/
theorem normal_chain_strong_weak_pairing (u v : ℕ → E) (U V : E) (C : ℝ)
    (hu : Tendsto u atTop (𝓝 U)) (hv : ∀ i, ‖v i‖ ≤ C)
    (hWeak : ∀ x : E, Tendsto (fun i => ⟪x, v i⟫_ℝ) atTop (𝓝 ⟪x, V⟫_ℝ)) :
    Tendsto (fun i => ⟪u i, v i⟫_ℝ) atTop (𝓝 ⟪U, V⟫_ℝ) := by
  have hNorm : Tendsto (fun i => ‖u i - U‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (hu.sub (tendsto_const_nhds (x := U))).norm
  have hUpper : Tendsto (fun i => ‖u i - U‖ * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hNorm.mul tendsto_const_nhds
  have hError : Tendsto (fun i => ⟪u i - U, v i⟫_ℝ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hUpper
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _))
  simpa only [inner_sub_left, sub_add_cancel, zero_add] using hError.add (hWeak U)


/-- The energy identity with neighboring traces yields the uniform bulk
gradient bound. The trace Hilbert spaces are allowed to vary with the
hypersurface. -/
theorem normal_chain_energy_bound
    {G : Type*} [NormedAddCommGroup G]
    {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    (a b : ∀ i, V i) (dv : ℕ → G) (C : ℝ)
    (hC : 0 ≤ C) (ha : ∀ i, ‖a i‖ ≤ C) (hb : ∀ i, ‖b i‖ ≤ C)
    (hEnergy : ∀ i, ‖dv i‖^2 = ⟪a i, b i⟫_ℝ) :
    ∀ i, ‖dv i‖ ≤ C := by
  intro i
  have hAbs := abs_real_inner_le_norm (a i) (b i)
  have hMul := mul_le_mul (ha i) (hb i) (norm_nonneg _) hC
  apply (sq_le_sq₀ (norm_nonneg _) hC).mp
  rw [hEnergy i, pow_two]
  exact (le_abs_self _).trans (hAbs.trans hMul)

/-- Passage to the limit in the two terms of the chain-pairing identity.
The Hessian term tends to zero against a bounded test, and the gradient
term uses genuine strong times weak Hilbert convergence. -/
theorem normal_chain_boundary_pairing_limit {T : Type*} [NormedAddCommGroup T]
    [InnerProductSpace ℝ T]
    (test reg : ℕ → T) (u v : ℕ → E) (U V : E)
    (n C L : ℝ) (pairing : ℕ → ℝ)
    (hReg : Tendsto reg atTop (𝓝 0)) (hTest : ∀ i, ‖test i‖ ≤ C)
    (hu : Tendsto u atTop (𝓝 U)) (hv : ∀ i, ‖v i‖ ≤ L)
    (hWeak : ∀ x : E, Tendsto (fun i => ⟪x, v i⟫_ℝ) atTop (𝓝 ⟪x, V⟫_ℝ))
    (hIdentity : ∀ i, pairing i = ⟪reg i, test i⟫_ℝ + n * ⟪u i, v i⟫_ℝ) :
    Tendsto pairing atTop (𝓝 (n * ⟪U, V⟫_ℝ)) := by
  have hNorm : Tendsto (fun i => ‖reg i‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hReg.norm
  have hUpper : Tendsto (fun i => ‖reg i‖ * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hNorm.mul tendsto_const_nhds
  have hFirst : Tendsto (fun i => ⟪reg i, test i⟫_ℝ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) hUpper
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hTest i) (norm_nonneg _))
  have hSecond := normal_chain_strong_weak_pairing u v U V L hu hv hWeak
  have hBoth := hFirst.add ((tendsto_const_nhds (x := n)).mul hSecond)
  simpa only [← funext hIdentity, zero_add] using hBoth

end Hilbert

end YauGap.Spectral
