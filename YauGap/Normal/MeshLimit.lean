module

public import YauGap.Normal.Mesh
public import YauGap.Spectral.NormalChainMeasureCompactness

/-! # Existence of a measure representing the Markov pairing -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology InnerProductSpace ContDiff

namespace YauGap.Normal.Mesh

open Resolvent

variable {n : ℕ} {M : Set (E (n+2))}

structure Approximation (hM : Hypersurface M) (P : ScalarL2 M →L[ℝ] ScalarL2 M) (δ : ℝ) where
  μ : FiniteMeasure (M × M)
  A : (E (n+2) → ℝ) → ScalarL2 M
  error : ∀ {f : E (n+2) → ℝ} (hf : Continuous f) {ε : ℝ}, Osc M δ ε f →
    ‖A f - surfaceL2 hM f hf‖ ≤ ε * ‖surfaceOneL2 hM‖
  pair : ∀ f g : E (n+2) → ℝ,
    (∫ z : M × M, f z.1.val * g z.2.val ∂μ) = ⟪A f,P (A g)⟫_ℝ

variable {hM : Hypersurface M} {P : ScalarL2 M →L[ℝ] ScalarL2 M}

theorem approximation_exists (h : Markov hM P) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (Approximation hM P δ) := by
  obtain ⟨I,ψ,w,hψ,h₀,h₁,hw,_,_,hp⟩ :=
    Sampling.exists_volumeHeatCoupling_weights hM P h.pos h.one h.symm hδ
  let ι : I → M := Subtype.val
  have hc i := (hψ i).1.continuous
  refine ⟨law ι w, interpolate hM ι ψ hc, ?_,?_⟩
  · intro f hf ε ho
    exact error hM ι ψ hc (fun i => (hψ i).2) h₀ h₁ hf ho
  · intro f g
    rw [law_integral ι w hw]
    exact hp hc (fun i => f (ι i).val) (fun i => g (ι i).val)

theorem Approximation.mass {δ : ℝ} (a : Approximation hM P δ) (h : Markov hM P) :
    a.μ.mass = ‖surfaceOneL2 hM‖₊ ^ 2 := by
  have h₁ : a.A (fun _ => 1) = surfaceOneL2 hM := by
    have he := a.error (f := fun _ => 1) continuous_const (ε := 0)
      (fun _ _ _ _ _ => by simp)
    rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at he
    exact he
  have he := a.pair (fun _ => 1) (fun _ => 1)
  simp only [h₁,h.one,real_inner_self_eq_norm_sq,mul_one,integral_const,smul_eq_mul] at he
  apply NNReal.eq
  exact he

theorem approximation_tendsto {δ : ℕ → ℝ} (a : ∀ i, Approximation hM P (δ i))
    (hδ : Tendsto δ atTop (𝓝 0)) {f : E (n+2) → ℝ} (hf : Continuous f) :
    Tendsto (fun i => (a i).A f) atTop (𝓝 (surfaceL2 hM f hf)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let ε' := ε / (‖surfaceOneL2 hM‖+1)
  have hε' : 0 < ε' := by unfold ε'; positivity
  have he : ε' * ‖surfaceOneL2 hM‖ < ε := by
    calc
      _ < ε' * (‖surfaceOneL2 hM‖+1) :=
        mul_lt_mul_of_pos_left (lt_add_one _) hε'
      _ = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨r,hr,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hM.1.uniformContinuousOn_of_continuous hf.continuousOn) ε' hε'
  filter_upwards [hδ.eventually_lt_const hr] with i hi
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((a i).error hf ?_) he
  intro x hx y hy hxy
  rw [← dist_eq_norm,dist_comm]
  exact (hu x hx y hy (hxy.trans hi)).le

theorem exists_compact_joint (h : Markov hM P) :
    ∃ μ : FiniteMeasure (M × M), ∀ (f g : E (n+2) → ℝ) (hf : Continuous f) (hg : Continuous g),
      (∫ z : M × M, f z.1.val * g z.2.val ∂μ) =
        ⟪surfaceL2 hM f hf,P (surfaceL2 hM g hg)⟫_ℝ := by
  let : CompactSpace M := isCompact_iff_compactSpace.mp hM.1
  let δ (i : ℕ) := 1 / ((i:ℝ)+1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let a (i : ℕ) : Approximation hM P (δ i) :=
    Classical.choice (approximation_exists h (by unfold δ; positivity))
  obtain ⟨σ,hσ,μ,hμ⟩ := Spectral.normal_chain_finite_measure_subsequence
    (fun i (_ : Unit) => (a i).μ) (‖surfaceOneL2 hM‖₊ ^ 2) (fun i _ => ((a i).mass h).le)
  refine ⟨μ (), fun f g hf hg => ?_⟩
  let F : C(M × M,ℝ) := ⟨fun z => f z.1.val * g z.2.val,by fun_prop⟩
  have ht := ((FiniteMeasure.continuous_integral_of_compactSpace F).tendsto _).comp (hμ ())
  apply tendsto_nhds_unique ht
  have ht' := ((approximation_tendsto a hδ hf).inner (𝕜 := ℝ)
    (P.continuous.tendsto _ |>.comp (approximation_tendsto a hδ hg))).comp hσ.tendsto_atTop
  exact ht'.congr fun i => ((a (σ i)).pair f g).symm

end YauGap.Normal.Mesh
