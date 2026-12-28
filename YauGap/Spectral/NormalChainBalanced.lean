module

public import YauGap.Spectral.Quadratic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Module

@[expose] public section

namespace YauGap.Spectral

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The positive-endpoint polynomial used to center the finite normal
chain. The two natural exponents are the shifted endpoint powers. -/
noncomputable def normalChainBalanced (P R : H →ₗ[ℝ] H) (p a b : ℕ) (u : H) : H :=
  (4 : ℝ)^p • ((P : H → H)^[a] ((R : H → H)^[b] u))

/-- On the invariant linear core the normalized Dirichlet-to-Neumann
operator replaces one positive factor of the first resolvent by the
complementary factor. -/
theorem normal_chain_balanced_step (X P R : H →ₗ[ℝ] H)
    (hSplit : ∀ u, P u + R u = u) (hXP : ∀ u, X (P u) = R u)
    (p a b : ℕ) (u : H) :
    X (normalChainBalanced P R p (a+1) b u) = normalChainBalanced P R p a (b+1) u := by
  have hComm : Function.Commute (P : H → H) (R : H → H) :=
    resolvent_commute P R hSplit
  simp only [normalChainBalanced, map_smul, Function.iterate_succ_apply']
  rw [hXP, ← (hComm.iterate_left a) ((R : H → H)^[b] u)]

omit [NormedSpace ℝ H] in
private theorem normal_chain_iterate_norm (P : H → H) (hP : ∀ u, ‖P u‖ ≤ ‖u‖)
    (a : ℕ) (u : H) : ‖P^[a] u‖ ≤ ‖u‖ := by
  induction a with
  | zero => exact le_rfl
  | succ a ih => rw [Function.iterate_succ_apply']; exact (hP _).trans ih

/-- All shifted filters in the finite chain obey uniform norm and
defect bounds, directly from the individual contractions. -/
theorem normal_chain_balanced_bounds (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (P R : H →ₗ[ℝ] H) (hPn : ∀ u, ‖P u‖ ≤ ‖u‖) (hRn : ∀ u, ‖R u‖ ≤ ‖u‖)
    (hP : ∀ u, defect B (P u) ≤ defect B u) (hR : ∀ u, defect B (R u) ≤ defect B u)
    (p a b : ℕ) (u : H) :
    ‖normalChainBalanced P R p a b u‖ ≤ (4 : ℝ)^p * ‖u‖ ∧
      defect B (normalChainBalanced P R p a b u) ≤ (16 : ℝ)^p * defect B u := by
  have h4 : 0 ≤ (4 : ℝ)^p := by positivity
  constructor
  · rw [normalChainBalanced, norm_smul, Real.norm_of_nonneg h4]
    exact mul_le_mul_of_nonneg_left ((normal_chain_iterate_norm P hPn a _).trans
      (normal_chain_iterate_norm R hRn b u)) h4
  · have hC : ((4 : ℝ)^p)^2 = (16 : ℝ)^p := by rw [pow_right_comm]; norm_num
    rw [normalChainBalanced, defect_smul, hC]
    exact mul_le_mul_of_nonneg_left ((iterate_defect_contract B P hP a _).trans
      (iterate_defect_contract B R hR b u)) (by positivity : 0 ≤ (16 : ℝ)^p)

/-- Near the normal midpoint, the unshifted centered polynomial
preserves the vector up to the small midpoint error. -/
theorem normal_chain_balanced_midpoint_error (P R : H →ₗ[ℝ] H)
    (hSplit : ∀ u, P u + R u = u) (hPn : ∀ u, ‖P u‖ ≤ ‖u‖) (hRn : ∀ u, ‖R u‖ ≤ ‖u‖)
    (p : ℕ) (u : H) :
    ‖normalChainBalanced P R p p p u - u‖ ≤ ((4 : ℝ)^(p+1)-1) * ‖(2 : ℝ) • P u - u‖ := by
  let T : H →ₗ[ℝ] H := (4 : ℝ) • (P.comp R)
  let D : H →ₗ[ℝ] H := (2 : ℝ) • P - LinearMap.id
  have hComm : Function.Commute (P : H → H) (R : H → H) :=
    resolvent_commute P R hSplit
  have hId (v : H) : T v - v = -D (D v) := by
    have hR (w : H) : R w = w - P w := eq_sub_of_add_eq (by simpa only [add_comm] using hSplit w)
    simp only [T, D, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, hR, map_sub, map_smul]
    module
  have hT (v : H) : ‖T v‖ ≤ 4 * ‖v‖ := by
    simp only [T, LinearMap.smul_apply, LinearMap.comp_apply, norm_smul, Real.norm_ofNat]
    exact mul_le_mul_of_nonneg_left ((hPn _).trans (hRn _)) (by norm_num)
  have hD (v : H) : ‖D v‖ ≤ 3 * ‖v‖ := by
    calc
      _ ≤ 2 * ‖P v‖ + ‖v‖ := by
        simpa only [D, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          norm_smul, Real.norm_ofNat] using norm_sub_le ((2 : ℝ) • P v) v
      _ ≤ 2 * ‖v‖ + ‖v‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (hPn v) (by norm_num : (0 : ℝ) ≤ 2)) le_rfl
      _ = _ := by ring
  have hApprox : ∀ k : ℕ, ‖(T : H → H)^[k] u - u‖ ≤ ((4 : ℝ)^(k+1)-1) * ‖D u‖ := by
    intro k
    induction k with
    | zero => simp only [Function.iterate_zero_apply, sub_self, norm_zero]; positivity
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      let v := (T : H → H)^[k] u
      calc
        ‖T v - u‖ ≤ ‖T v - T u‖ + ‖T u - u‖ := by simpa only [dist_eq_norm] using dist_triangle (T v) (T u) u
        _ ≤ 4 * ‖v - u‖ + 3 * ‖D u‖ := by
          rw [← map_sub, hId, norm_neg]
          exact add_le_add (hT _) (hD _)
        _ ≤ 4 * (((4 : ℝ)^(k+1)-1) * ‖D u‖) + 3 * ‖D u‖ :=
          add_le_add (mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 4)) le_rfl
        _ = _ := by rw [pow_succ (4 : ℝ) (k+1)]; ring
  have hPow (k : ℕ) : (T : H → H)^[k] u = normalChainBalanced P R k k k u := by
    induction k with
    | zero => simp [normalChainBalanced]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [T, normalChainBalanced, LinearMap.smul_apply, LinearMap.comp_apply, map_smul,
        smul_smul, Function.iterate_succ_apply']
      rw [← (hComm.iterate_left k) ((R : H → H)^[k] u), pow_succ', mul_comm ((4 : ℝ)^k)]
  simpa only [hPow p, D, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] using hApprox p

end YauGap.Spectral
