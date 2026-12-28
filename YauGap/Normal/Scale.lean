module

public import YauGap.Normal.Budget

/-! # Surface filters in the original positive frequency variable -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Function
open scoped Topology

namespace YauGap.Normal

open Spectral

variable {n : ℕ} {M : Set (E (n+2))} (hM : Hypersurface M) (hn : 0 < n)

def scaleFilter (p : ℕ) (j : ℤ) (x : testSpace hM) (r : ℝ) :=
  logChain hM hn p j x (Real.log r)

theorem embed_scaleFilter (p : ℕ) (j : ℤ) (x : testSpace hM) {r : ℝ} (hr : 0 < r) :
    embed hM (scaleFilter hM hn p j x r) =
      normalChainResolventFilter (inverseNormal hM) r⁻¹ p j (embed hM x) := by
  rw [scaleFilter,embed_logChain,Real.exp_neg,Real.exp_log hr]

theorem scaleFilter_graph (p : ℕ) (j : ℤ) (x : testSpace hM) {r : ℝ} (hr : 0 < r)
    (hj₁ : -(p : ℤ) ≤ j) (hj₂ : j < p) :
    IsNormalPair hM (embed hM (scaleFilter hM hn p j x r)).val
      (r • (embed hM (scaleFilter hM hn p (j+1) x r)).val) := by
  rw [embed_scaleFilter hM hn p _ _ hr, embed_scaleFilter hM hn p _ _ hr]
  simpa only [IsNormalPair, inv_inv] using normal_chain_resolvent_graph (centered hM)
    (inverseNormal hM) (inv_pos.mpr hr) p hj₁ hj₂ (embed hM x)

theorem scaleFilter_budget {p : ℕ} (hp : 2 ≤ p) {j : ℤ} (hj : j = 0 ∨ j = 1)
    (x : testSpace hM) :
    IntegrableOn (fun r => r⁻¹ * B hM (scaleFilter hM hn p j x r)
      (scaleFilter hM hn p j x r)) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), r⁻¹ * B hM (scaleFilter hM hn p j x r)
      (scaleFilter hM hn p j x r)) ≤ 16 ^ p * B hM x x / 2 := by
  obtain ⟨hi,hb⟩ := energy_budget hM hn hp hj x
  exact ⟨(integrableOn_comp_log_Ioi_zero _).mpr hi,
    (integral_comp_log_Ioi_zero (energy hM hn p j x)).trans_le hb⟩

end YauGap.Normal
