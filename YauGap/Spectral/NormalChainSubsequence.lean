module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.WeakDual

@[expose] public section

open Filter Function Set
open scoped InnerProductSpace Topology

namespace YauGap.Spectral

/-- Extract one subsequence for all chain indices. In the energy Hilbert
space it converges weakly, and in the compact image it converges strongly
to the image of the same limit. -/
theorem normal_chain_common_weak_strong_subsequence
    {H L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [CompleteSpace L] {ι : Type*} [Finite ι] (A : H →L[ℝ] L)
    (f : ℕ → ι → H) (R : ℝ) (hR : ∀ n j, ‖f n j‖ ≤ R)
    (K : ι → Set L) (hK : ∀ j, IsCompact (K j)) (hfK : ∀ n j, A (f n j) ∈ K j) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ V : ι → H, ∀ j,
      (∀ y : H, Tendsto (fun n => ⟪f (σ n) j, y⟫_ℝ) atTop (𝓝 ⟪V j, y⟫_ℝ)) ∧
      Tendsto (fun n => A (f (σ n) j)) atTop (𝓝 (A (V j))) := by
  let D := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) R
  have hD : IsCompact D := WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) R
  let : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let : TopologicalSpace.MetrizableSpace D := WeakDual.metrizable_of_isCompact ℝ H D hD
  let (j : ι) : CompactSpace (K j) := isCompact_iff_compactSpace.mp (hK j)
  let F (n : ℕ) (j : ι) : D × K j := by
    let g := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (f n j))
    have hDg : g ∈ D := by
      change WeakDual.toStrongDual g ∈ Metric.closedBall _ _
      rw [Metric.mem_closedBall, dist_zero_right]
      simpa [g] using hR n j
    exact (⟨g, hDg⟩, ⟨A (f n j), hfK n j⟩)
  obtain ⟨p, σ, hσ, hConv⟩ := CompactSpace.tendsto_subseq F
  let V (j : ι) : H := (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual (p j).1)
  refine ⟨σ, hσ, V, fun j => ?_⟩
  have hC := tendsto_pi_nhds.mp hConv j
  have hV (y : H) : Tendsto (fun n => ⟪f (σ n) j, y⟫_ℝ) atTop (𝓝 ⟪V j, y⟫_ℝ) := by
    have hEval : Continuous (fun q : D × K j => (q.1 : WeakDual ℝ H) y) :=
      WeakDual.continuous_eval (continuous_subtypeVal.comp continuous_fst) y
    have hLimit : (p j).1.val y = ⟪V j, y⟫_ℝ := by
      simp [V]
    have hSeq : (fun n => (F (σ n) j).1.val y) = fun n => ⟪f (σ n) j, y⟫_ℝ := by
      funext n
      rfl
    have hEvalLimit := (hEval.tendsto (p j)).comp hC
    change Tendsto (fun n => (F (σ n) j).1.val y) atTop (𝓝 ((p j).1.val y)) at hEvalLimit
    simpa only [hSeq, hLimit] using hEvalLimit
  refine ⟨hV, ?_⟩
  have hA : Tendsto (fun n => A (f (σ n) j)) atTop (𝓝 (p j).2.val) :=
    ((continuous_subtypeVal.comp continuous_snd).tendsto (p j)).comp hC
  have hMatch : (p j).2.val = A (V j) := by
    apply ext_inner_right ℝ
    intro y
    have h1 : Tendsto (fun i => ⟪A (f (σ i) j), y⟫_ℝ) atTop (𝓝 ⟪(p j).2.val, y⟫_ℝ) :=
      hA.inner (tendsto_const_nhds (x := y))
    have h2 := hV (A.adjoint y)
    simp only [A.adjoint_inner_right] at h2
    exact tendsto_nhds_unique h1 h2
  rwa [hMatch] at hA

/-- The original sequence converges when every subsequence admits a
further subsequence with the claimed limit. -/
theorem normal_chain_tendsto_of_further_subsequences {X : Type*} [TopologicalSpace X]
    (v : ℕ → X) (x : X)
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      Tendsto (fun n => v (σ (τ n))) atTop (𝓝 x)) : Tendsto v atTop (𝓝 x) := by
  by_contra hNo
  rw [tendsto_def] at hNo
  push Not at hNo
  obtain ⟨U, hU, hV⟩ := hNo
  have hFreq : ∃ᶠ n in atTop, v n ∉ U := not_eventually.mp hV
  obtain ⟨σ, hσ, hσU⟩ := extraction_of_frequently_atTop hFreq
  obtain ⟨τ, _, hτ⟩ := h σ hσ
  exact (hτ.eventually hU).exists.elim fun n hn => hσU (τ n) hn

end YauGap.Spectral
