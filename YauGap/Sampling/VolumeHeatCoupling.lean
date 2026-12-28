module

public import YauGap.Sampling.VolumeFiniteCutoffs
public import YauGap.Resolvent.FullL2

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Metric Set YauGap.Resolvent
open scoped BigOperators ContDiff InnerProductSpace

variable {n : ℕ} {M : Set (E (n + 2))}

/-- At each finite mesh size, a positive stationary symmetric operator
on surface L² supplies joint weights with both correct discrete
marginals. The weights test the operator against the interpolated
observables from the same smooth partition. -/
theorem exists_volumeHeatCoupling_weights (hM : Hypersurface M)
    (P : ScalarL2 M →L[ℝ] ScalarL2 M)
    (h_pos : ∀ u : ScalarL2 M, (∀ᵐ x ∂surfaceMeasure M, 0 ≤ u x) →
      ∀ᵐ x ∂surfaceMeasure M, 0 ≤ (P u) x)
    (h_one : P (surfaceOneL2 hM) = surfaceOneL2 hM)
    (h_sym : ∀ u v : ScalarL2 M, ⟪P u, v⟫_ℝ = ⟪u, P v⟫_ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (I : Finset M) (ψ : I → E (n + 2) → ℝ) (w : I → I → ℝ),
      (∀ i, ContDiff ℝ ∞ (ψ i) ∧ tsupport (ψ i) ⊆ ball i.1.1 δ) ∧
      (∀ i x, 0 ≤ ψ i x) ∧ (∀ x ∈ M, ∑ i, ψ i x = 1) ∧
      (∀ i j, 0 ≤ w i j) ∧
      (∀ i, ∑ j, w i j = ∫ x, ψ i x ∂surfaceMeasure M) ∧
      (∀ j, ∑ i, w i j = ∫ x, ψ j x ∂surfaceMeasure M) ∧
      ∀ (hψ : ∀ i, Continuous (ψ i)) (a b : I → ℝ),
        (∑ i, ∑ j, a i * b j * w i j) =
          ⟪∑ i, a i • surfaceL2 hM (ψ i) (hψ i), P (∑ j, b j • surfaceL2 hM (ψ j) (hψ j))⟫_ℝ := by
  classical
  have h_cover : M ⊆ ⋃ i : M, ball i.1 δ := fun x hx =>
    mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self hδ⟩
  obtain ⟨I, ψ, hψ, hψ₀, h_sum⟩ := exists_finite_smooth_cutoffs_of_isCompact hM.1
    (fun i : M => ball i.1 δ) (fun _ => isOpen_ball) h_cover
  let u (i : I) := surfaceL2 hM (ψ i) (hψ i).1.continuous
  let w (i j : I) := ⟪u i, P (u j)⟫_ℝ
  have h_ae (i : I) : (u i : E (n + 2) → ℝ) =ᵐ[surfaceMeasure M] ψ i :=
    surfaceL2_ae hM (ψ i) (hψ i).1.continuous
  have h_nonneg (i : I) : ∀ᵐ x ∂surfaceMeasure M, 0 ≤ u i x :=
    (h_ae i).mono (fun x h => by rw [h]; exact hψ₀ i x)
  have h_sumL2 : ∑ i, u i = surfaceOneL2 hM := by
    apply Lp.ext
    have h_each : ∀ᵐ x ∂surfaceMeasure M, ∀ i ∈ (Finset.univ : Finset I), u i x = ψ i x :=
      (eventually_all_finset _).2 (fun i _ => h_ae i)
    have hM_ae : ∀ᵐ x ∂surfaceMeasure M, x ∈ M := ae_restrict_mem hM.1.measurableSet
    have h_unit : (surfaceOneL2 hM : E (n + 2) → ℝ) =ᵐ[surfaceMeasure M] fun _ => 1 :=
      surfaceL2_ae hM (fun _ => 1) continuous_const
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ u, h_each, hM_ae, h_unit] with x hu he hx h1
    rw [hu, h1]
    exact (Finset.sum_congr rfl he).trans (h_sum x hx)
  have h_w₀ (i j : I) : 0 ≤ w i j := by
    change 0 ≤ ⟪u i, P (u j)⟫_ℝ
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [h_nonneg i, h_pos (u j) (h_nonneg j)] with x h₀ h₁
    change (0 : ℝ) ≤ ⟪u i x, (P (u j)) x⟫_ℝ
    simpa only [RCLike.inner_apply', RCLike.conj_to_real] using mul_nonneg h₀ h₁
  have h_row (i : I) : ∑ j, w i j = ∫ x, ψ i x ∂surfaceMeasure M := by
    change (∑ j, ⟪u i, P (u j)⟫_ℝ) = _
    rw [← inner_sum, ← map_sum, h_sumL2, h_one]
    change ⟪surfaceL2 hM (ψ i) (hψ i).1.continuous, surfaceL2 hM (fun _ => 1) continuous_const⟫_ℝ = _
    rw [inner_surfaceL2]
    simp [surfaceInner]
  have h_wsym (i j : I) : w i j = w j i := by
    exact (h_sym (u i) (u j)).symm.trans (real_inner_comm (u j) (P (u i)))
  refine ⟨I, ψ, w, fun i => ⟨(hψ i).1, (hψ i).2.2⟩, hψ₀, h_sum,
    h_w₀, h_row, fun j => ?_, ?_⟩
  · simp_rw [fun i => h_wsym i j]
    exact h_row j
  · intro _ a b
    change (∑ i, ∑ j, a i * b j * w i j) = ⟪∑ i, a i • u i, P (∑ j, b j • u j)⟫_ℝ
    rw [sum_inner, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, real_inner_smul_right, real_inner_smul_left]
    dsimp only [w]
    ring

end YauGap.Sampling
