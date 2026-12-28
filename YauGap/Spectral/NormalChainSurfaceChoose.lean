module

public import YauGap.Spectral.NormalChainChooseSequence
public import YauGap.Normal.Budget

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace YauGap.Spectral

open Normal

variable {n : ℕ} {M : Set (E (n+2))}

private theorem normal_chain_surface_budget (hM : Hypersurface M) (hn : 0 < n)
    (x : testSpace hM) (p : ℕ) (hp : 2 ≤ p) :
    let D (t : ℝ) := defect (B hM).toBilinForm
      (normalChainLiftedFilter (logP hM hn) (logR hM hn) t p 0 x) +
        defect (B hM).toBilinForm (normalChainLiftedFilter (logP hM hn) (logR hM hn) t p 1 x)
    Integrable D ∧ (∫ t, D t) ≤ (16 : ℝ)^p * defect (B hM).toBilinForm x := by
  obtain ⟨h₀, h₀B⟩ := energy_budget hM hn hp (j := 0) (Or.inl rfl) x
  obtain ⟨h₁, h₁B⟩ := energy_budget hM hn hp (j := 1) (Or.inr rfl) x
  change Integrable (fun t => energy hM hn p 0 x t + energy hM hn p 1 x t) ∧
    (∫ t, energy hM hn p 0 x t + energy hM hn p 1 x t) ≤ (16 : ℝ)^p * B hM x x
  refine ⟨h₀.add h₁, ?_⟩
  rw [integral_add h₀ h₁]
  linarith only [h₀B, h₁B]

private theorem normal_chain_surface_pair (hM : Hypersurface M)
    {r : ℝ} (hr : 0 < r) (g q : testSpace hM)
    (h : (inverseNormal hM).op (embed hM q) = r⁻¹ • embed hM g) :
    IsNormalPair hM (embed hM g).val (r • (embed hM q).val) := by
  refine ⟨r • embed hM q, rfl, ?_⟩
  rw [map_smul, h, smul_inv_smul₀ hr.ne',
    (centered hM).orthogonalProjectionOnto_mem_subspace_eq_self]

/-- The beta filter selects normalized smooth surface traces, with the
actual normal graph relation and small intrinsic and normal defects.
The input is a sequence of centered unit smooth traces whose intrinsic
defect relative to (n/2) vanishes. -/
theorem normal_chain_choose_hypersurfaces (hn : 0 < n) (M : ℕ → Set (E (n+2)))
    (hM : ∀ i, Hypersurface (M i)) (v : ∀ i, testSpace (hM i))
    (hv : ∀ i, ‖embed (hM i) (v i)‖ = 1)
    (hvB : Tendsto (fun i => B (hM i) (v i) (v i)) atTop (𝓝 0)) :
    ∃ (p : ℕ → ℕ) (r : ℕ → ℝ) (g q : ∀ i, testSpace (hM i)),
      (∀ i, 2 ≤ p i) ∧ Tendsto p atTop atTop ∧
      (∀ i, 0 < r i ∧ ‖embed (hM i) (g i)‖ = 1 ∧
        IsNormalPair (hM i) (embed (hM i) (g i)).val (r i • (embed (hM i) (q i)).val)) ∧
      Tendsto (fun i => B (hM i) (g i) (g i) + B (hM i) (q i) (q i)) atTop (𝓝 0) ∧
      Tendsto (fun i => ‖embed (hM i) (q i) - embed (hM i) (g i)‖) atTop (𝓝 0) ∧
      Tendsto (fun i => ‖(2 : ℝ) • (inverseNormal (hM i)).P (r i)⁻¹ (embed (hM i) (g i)) -
        embed (hM i) (g i)‖) atTop (𝓝 0) := by
  have hP (i : ℕ) (t : ℝ) (x : testSpace (hM i)) :
      embed (hM i) (logP (hM i) hn t x) =
        (inverseNormal (hM i)).P (Real.exp t)⁻¹ (embed (hM i) x) := by
    rw [← Real.exp_neg]
    exact embed_P (hM i) hn (Real.exp_pos (-t)) x
  have hR (i : ℕ) (t : ℝ) (x : testSpace (hM i)) :
      embed (hM i) (logR (hM i) hn t x) =
        (inverseNormal (hM i)).R (Real.exp t)⁻¹ (embed (hM i) x) := by
    rw [← Real.exp_neg]
    exact embed_R (hM i) hn (Real.exp_pos (-t)) x
  obtain ⟨p, t, g, q, hp, hPinfty, hPair, hSmallB, hSmallL2, hCenter⟩ :=
    normal_chain_choose_log_sequence (fun i => inverseNormal (hM i))
      (fun i => (embed (hM i)).toLinearMap) (fun i => logP (hM i) hn) (fun i => logR (hM i) hn)
      hP hR (fun i => (B (hM i)).toBilinForm) (fun i => B_nonneg (hM i) hn) v hv hvB
      (fun i p hp => normal_chain_surface_budget (hM i) hn (v i) p hp)
  refine ⟨p, fun i => Real.exp (t i), g, q, hp, hPinfty, ?_, hSmallB, hSmallL2, hCenter⟩
  intro i
  have hr := Real.exp_pos (t i)
  exact ⟨hr, (hPair i).1, normal_chain_surface_pair (hM i) hr (g i) (q i) (hPair i).2⟩

end YauGap.Spectral
