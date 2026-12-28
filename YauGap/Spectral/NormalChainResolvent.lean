module

public import YauGap.Spectral.NormalChainBalanced
public import YauGap.Normal.Resolvent
public import YauGap.Normal.Graph

@[expose] public section

open scoped InnerProductSpace

namespace YauGap.Spectral

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The genuine compact inverse resolvent produces the integer-indexed
positive-endpoint polynomial without requiring negative operator powers
to act on arbitrary Hilbert vectors. -/
noncomputable def normalChainResolventFilter (T : Normal.PositiveCompact H)
    (s : ℝ) (p : ℕ) (j : ℤ) (u : H) : H :=
  normalChainBalanced (T.P s).toLinearMap (T.R s).toLinearMap p
    ((p : ℤ) - j).toNat ((p : ℤ) + j).toNat u

/-- The reciprocal normal graph relation is proved in the correct
direction by applying the bounded inverse to the adjacent filtered
trace. -/
theorem normal_chain_resolvent_step (T : Normal.PositiveCompact H) {s : ℝ} (hs : 0 < s)
    (p : ℕ) {j : ℤ} (hj₁ : -(p : ℤ) ≤ j) (hj₂ : j < p) (u : H) :
    T.op (normalChainResolventFilter T s p (j+1) u) =
      s • normalChainResolventFilter T s p j u := by
  let P : H →ₗ[ℝ] H := (T.P s).toLinearMap
  let R : H →ₗ[ℝ] H := (T.R s).toLinearMap
  let a := ((p : ℤ)-(j+1)).toNat
  let b := ((p : ℤ)+j).toNat
  have ha : ((p : ℤ)-j).toNat = a+1 := by dsimp [a]; omega
  have hb : ((p : ℤ)+(j+1)).toNat = b+1 := by dsimp [b]; omega
  have hComm : Function.Commute (P : H → H) (R : H → H) :=
    resolvent_commute P R (T.split hs)
  have hFactor (v : H) : T.op (R v) = s • P v := by
    change T.op (s • T.flux s v) = s • T.op (T.flux s v)
    exact map_smul T.op s _
  unfold normalChainResolventFilter
  rw [ha, hb]
  change T.op (normalChainBalanced P R p a (b+1) u) = s • normalChainBalanced P R p (a+1) b u
  simp only [normalChainBalanced, Function.iterate_succ_apply', map_smul]
  rw [(hComm.iterate_left a) ((R : H → H)^[b] u), hFactor, smul_comm]

/-- The uniform Hilbert and centered quadratic-defect bounds apply to
all the indexed filters of the actual normal resolvent. -/
theorem normal_chain_resolvent_bounds (T : Normal.PositiveCompact H) {s : ℝ} (hs : 0 < s)
    (B : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (hSym : ∀ u v, B u v = B v u)
    (hPos : ∀ u, 0 ≤ B u u) (hCross : ∀ u, 0 ≤ B (T.P s u) (T.R s u))
    (p : ℕ) (j : ℤ) (u : H) :
    ‖normalChainResolventFilter T s p j u‖ ≤ (4 : ℝ)^p * ‖u‖ ∧
      defect B (normalChainResolventFilter T s p j u) ≤ (16 : ℝ)^p * defect B u := by
  let P : H →ₗ[ℝ] H := (T.P s).toLinearMap
  let R : H →ₗ[ℝ] H := (T.R s).toLinearMap
  have hPn (v : H) : ‖P v‖ ≤ ‖v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have h := T.norm_split hs v
    change ‖P v‖^2 + ‖R v‖^2 ≤ ‖v‖^2 at h
    linarith only [h, sq_nonneg ‖R v‖]
  have hRn (v : H) : ‖R v‖ ≤ ‖v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have h := T.norm_split hs v
    change ‖P v‖^2 + ‖R v‖^2 ≤ ‖v‖^2 at h
    linarith only [h, sq_nonneg ‖P v‖]
  have h := resolvent_defect_contract B hSym hPos P R (T.split hs) hCross
  exact normal_chain_balanced_bounds B P R hPn hRn (fun u => (h u).1) (fun u => (h u).2)
    p _ _ u

/-- On the centered subspace, the actual unbounded reciprocal graph
contains the adjacent positive-frequency filter at exactly rate (1/s). -/
theorem normal_chain_resolvent_graph
    (V : Submodule ℝ H) [CompleteSpace V] (T : Normal.PositiveCompact V)
    {s : ℝ} (hs : 0 < s) (p : ℕ) {j : ℤ} (hj₁ : -(p : ℤ) ≤ j) (hj₂ : j < p) (u : V) :
    Normal.Reciprocal.pair V T (normalChainResolventFilter T s p j u).val
      (s⁻¹ • (normalChainResolventFilter T s p (j+1) u).val) := by
  let u₀ := normalChainResolventFilter T s p j u
  let u₁ := normalChainResolventFilter T s p (j+1) u
  refine ⟨s⁻¹ • u₁, rfl, ?_⟩
  rw [map_smul, show T.op u₁ = s • u₀ from normal_chain_resolvent_step T hs p hj₁ hj₂ u,
    inv_smul_smul₀ hs.ne', V.orthogonalProjectionOnto_mem_subspace_eq_self]

end YauGap.Spectral
