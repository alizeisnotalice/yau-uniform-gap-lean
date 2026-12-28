module

public import YauGap.Spectral.NormalChainResolvent
public import YauGap.Spectral.Beta
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace YauGap.Spectral

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The resolvent adjoint identity follows directly from the two
shifted-inverse equations. -/
theorem normal_chain_flux_symmetric (T : Normal.PositiveCompact H) {s : ℝ} (hs : 0 < s) :
    (T.flux s).IsSymmetric := by
  intro x y
  have hx : x = T.op (T.flux s x) + s • T.flux s x := (T.flux_iff hs x _).1 rfl
  have hy : y = T.op (T.flux s y) + s • T.flux s y := (T.flux_iff hs y _).1 rfl
  calc
    _ = ⟪T.flux s x, T.op (T.flux s y) + s • T.flux s y⟫_ℝ :=
      congrArg _ hy
    _ = ⟪T.op (T.flux s x) + s • T.flux s x, T.flux s y⟫_ℝ := by
      rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      exact congrArg (fun a => a + s * ⟪T.flux s x, T.flux s y⟫_ℝ)
        (T.symmetric (T.flux s x) (T.flux s y)).symm
    _ = _ := congrArg (fun z => ⟪z,T.flux s y⟫_ℝ) hx.symm

theorem normal_chain_R_symmetric (T : Normal.PositiveCompact H) {s : ℝ} (hs : 0 < s) :
    (T.R s).IsSymmetric := by
  intro x y
  change ⟪s • T.flux s x, y⟫_ℝ = ⟪x, s • T.flux s y⟫_ℝ
  rw [real_inner_smul_left, real_inner_smul_right]
  exact congrArg (s * ·) (normal_chain_flux_symmetric T hs x y)

theorem normal_chain_P_symmetric (T : Normal.PositiveCompact H) {s : ℝ} (hs : 0 < s) :
    (T.P s).IsSymmetric := by
  have h (x : H) : T.P s x = x-T.R s x := eq_sub_of_add_eq (T.split hs x)
  intro x y
  change ⟪T.P s x, y⟫_ℝ = ⟪x, T.P s y⟫_ℝ
  have hs' : ⟪T.R s x, y⟫_ℝ = ⟪x, T.R s y⟫_ℝ :=
    normal_chain_R_symmetric T hs x y
  rw [h x, h y, inner_sub_left, inner_sub_right, hs']

private theorem normal_chain_iterate_coefficient (A : H → H) (L : H → ℝ) (m : ℝ)
    (h : ∀ x, L (A x) = m * L x) (k : ℕ) (u : H) :
    L (A^[k] u) = m^k * L u := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', h, ih, pow_succ', mul_assoc]

/-- The pointwise coefficient of the balanced filter in the actual
complete normal Hilbert basis. -/
theorem normal_chain_balanced_coefficient (T : Normal.PositiveCompact H) {s : ℝ} (hs : 0 < s)
    (p a b : ℕ) (u : H) (i : T.SpectralIndex) :
    (T.spectralBasis).repr
        (normalChainBalanced (T.P s).toLinearMap (T.R s).toLinearMap p a b u) i =
      (4 : ℝ)^p * (i.1 / (i.1+s))^a * (s / (i.1+s))^b * (T.spectralBasis).repr u i := by
  let L (x : H) := (T.spectralBasis).repr x i
  have hP (x : H) : L (T.P s x) = (i.1 / (i.1+s)) * L x := by
    simp only [L, HilbertBasis.repr_apply_apply]
    have hSym : ⟪T.spectralBasis i, T.P s x⟫_ℝ = ⟪T.P s (T.spectralBasis i), x⟫_ℝ :=
      (normal_chain_P_symmetric T hs (T.spectralBasis i) x).symm
    rw [hSym, T.P_basis hs, real_inner_smul_left]
  have hR (x : H) : L (T.R s x) = (s / (i.1+s)) * L x := by
    simp only [L, HilbertBasis.repr_apply_apply]
    have hSym : ⟪T.spectralBasis i, T.R s x⟫_ℝ = ⟪T.R s (T.spectralBasis i), x⟫_ℝ :=
      (normal_chain_R_symmetric T hs (T.spectralBasis i) x).symm
    rw [hSym, T.R_basis hs, real_inner_smul_left]
  change L ((4 : ℝ)^p • ((T.P s : H → H)^[a] ((T.R s : H → H)^[b] u))) = _
  have hS (c : ℝ) (x : H) : L (c • x) = c * L x := by
    simp only [L, HilbertBasis.repr_apply_apply, real_inner_smul_right]
  rw [hS, normal_chain_iterate_coefficient (T.P s) L _ hP a,
    normal_chain_iterate_coefficient (T.R s) L _ hR b]
  ring

/-- The unshifted and once-shifted filters have the exact relative
normal multipliers used in the spectral integrals of the selection
argument. -/
theorem normal_chain_beta_filter_coefficients (T : Normal.PositiveCompact H) {r : ℝ} (hr : 0 < r)
    (p : ℕ) (hp : 1 ≤ p) (u : H) (i : T.SpectralIndex) :
    let s := r⁻¹
    let z := i.1⁻¹ / r
    let g := normalChainBalanced (T.P s).toLinearMap (T.R s).toLinearMap p p p u
    let q := normalChainBalanced (T.P s).toLinearMap (T.R s).toLinearMap p (p-1) (p+1) u
    (T.spectralBasis).repr g i = scalarFilter p z * (T.spectralBasis).repr u i ∧
      (T.spectralBasis).repr (q-g) i = ((z-1) * scalarFilter p z) * (T.spectralBasis).repr u i := by
  let s := r⁻¹
  let z := i.1⁻¹ / r
  let A := i.1 / (i.1+s)
  let B := s / (i.1+s)
  let g := normalChainBalanced (T.P s).toLinearMap (T.R s).toLinearMap p p p u
  let q := normalChainBalanced (T.P s).toLinearMap (T.R s).toLinearMap p (p-1) (p+1) u
  let v := (T.spectralBasis).repr u i
  have hs : 0 < s := inv_pos.mpr hr
  have hi := T.spectralValue_pos i
  have hS := add_pos hi hs
  have hz : 0 < z := div_pos (inv_pos.mpr hi) hr
  have hRel : z * i.1 = s := by
    dsimp [z, s]
    field_simp [hi.ne', hr.ne']
  have hB : B = z*A := by
    dsimp only [A, B]
    rw [← mul_div_assoc, hRel]
  have hAB : A * B = z/(1+z)^2 := by
    dsimp only [A, B]
    have hDenom : i.1+s = (1+z)*i.1 := by rw [add_mul, one_mul, hRel]
    rw [hDenom, ← hRel]
    field_simp [hi.ne', (add_pos zero_lt_one hz).ne'] <;> ring
  have hG : (4 : ℝ)^p * A^p * B^p = scalarFilter p z := by
    rw [scalarFilter, ← hAB, mul_pow]
    ring
  have hQ : (4 : ℝ)^p * A^(p-1) * B^(p+1) = z * scalarFilter p z := by
    have hp₁ : p-1+1 = p := by omega
    calc
      _ = ((4 : ℝ)^p * A^(p-1) * B^p) * B := by rw [pow_succ B]; ring
      _ = z * ((4 : ℝ)^p * (A^(p-1)*A) * B^p) := by rw [hB]; ring
      _ = _ := by rw [← pow_succ A, hp₁, hG]
  have hg : (T.spectralBasis).repr g i = scalarFilter p z * v := by
    dsimp only [g]
    rw [normal_chain_balanced_coefficient T hs p p p u i]
    exact congrArg (fun x => x * v) hG
  have hq : (T.spectralBasis).repr q i = (z * scalarFilter p z) * v := by
    dsimp only [q]
    rw [normal_chain_balanced_coefficient T hs]
    exact congrArg (fun x => x * v) hQ
  change (T.spectralBasis).repr g i = scalarFilter p z * v ∧
    (T.spectralBasis).repr (q-g) i = ((z-1) * scalarFilter p z) * v
  refine ⟨hg, ?_⟩
  rw [map_sub, FunLike.coe_sub, Pi.sub_apply, hg, hq]
  change _ = ((z-1) * scalarFilter p z) * v
  ring

end YauGap.Spectral
