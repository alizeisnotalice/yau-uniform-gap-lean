module

public import YauGap.Normal.Positive
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import YauGap.Sampling.VolumeHeatCoupling

/-! # Finite couplings from smooth partitions of the surface -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology InnerProductSpace ContDiff

namespace YauGap.Normal

open Resolvent

variable {n : ℕ} {M : Set (E (n+2))}

/-- Positivity and stationarity data on the actual scalar surface space. -/
structure Markov (hM : Hypersurface M) (P : ScalarL2 M →L[ℝ] ScalarL2 M) : Prop where
  pos : ∀ u : ScalarL2 M, (∀ᵐ x ∂surfaceMeasure M, 0 ≤ u x) →
    ∀ᵐ x ∂surfaceMeasure M, 0 ≤ (P u) x
  one : P (surfaceOneL2 hM) = surfaceOneL2 hM
  symm : ∀ u v, ⟪P u,v⟫_ℝ = ⟪u,P v⟫_ℝ

theorem fullP_markov (hM : Hypersurface M) {s : ℝ} (hs : 0 < s) : Markov hM (fullP hM s) :=
  ⟨fun _ => fullP_nonneg hM hs,by simpa only [one_smul] using fullP_constant hM s 1,
    fullP_symmetric hM hs⟩

theorem Markov.square {hM : Hypersurface M} {P : ScalarL2 M →L[ℝ] ScalarL2 M}
    (h : Markov hM P) : Markov hM (P.comp P) := by
  refine ⟨fun u hu => h.pos _ (h.pos u hu),?_,fun u v => ?_⟩
  · rw [ContinuousLinearMap.comp_apply,h.one,h.one]
  · rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h.symm,h.symm]

namespace Mesh

variable {I : Type} [Fintype I]

def law {X : Type} [MeasurableSpace X] (ι : I → X) (w : I → I → ℝ) : FiniteMeasure (X × X) :=
  ⟨∑ p : I × I, (w p.1 p.2).toNNReal • Measure.dirac (ι p.1,ι p.2),by infer_instance⟩

theorem law_integral {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    (ι : I → X) (w : I → I → ℝ) (h : ∀ i j, 0 ≤ w i j) (F : X × X → ℝ) :
    (∫ x, F x ∂(law ι w : Measure (X × X))) =
      ∑ i, ∑ j, F (ι i,ι j) * w i j := by
  change (∫ x, F x ∂(∑ p : I × I, (w p.1 p.2).toNNReal •
    Measure.dirac (ι p.1,ι p.2))) = _
  rw [integral_finsetSum_measure (fun p _ =>
    (integrable_dirac (eNorm_lt_top)).smul_measure_nnreal),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul_nnreal_measure,integral_dirac]
  change ((w i j).toNNReal : ℝ) * F (ι i,ι j) = _
  rw [Real.coe_toNNReal _ (h i j),mul_comm]

def interpolate (hM : Hypersurface M) (ι : I → M) (ψ : I → E (n+2) → ℝ)
    (hψ : ∀ i, Continuous (ψ i)) (f : E (n+2) → ℝ) :=
  ∑ i, f (ι i).val • surfaceL2 hM (ψ i) (hψ i)

theorem interpolate_ae (hM : Hypersurface M) (ι : I → M) (ψ : I → E (n+2) → ℝ)
    (hψ : ∀ i, Continuous (ψ i)) (f : E (n+2) → ℝ) :
    ∀ᵐ x ∂surfaceMeasure M, interpolate hM ι ψ hψ f x = ∑ i, f (ι i).val * ψ i x := by
  let F i := f (ι i).val • surfaceL2 hM (ψ i) (hψ i)
  have h (i : I) : ∀ᵐ x ∂surfaceMeasure M, F i x = f (ι i).val * ψ i x := by
    filter_upwards [Lp.coeFn_smul (f (ι i).val) (surfaceL2 hM (ψ i) (hψ i)),
      surfaceL2_ae hM (ψ i) (hψ i)] with x hx he
    unfold F
    rw [hx,Pi.smul_apply,he,smul_eq_mul]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ F,
    (eventually_all_finset (Finset.univ : Finset I)).mpr (fun i _ => h i)] with x hx he
  exact hx.trans (Finset.sum_congr rfl he)


def Osc (M : Set (E (n+2))) (δ ε : ℝ) (f : E (n+2) → ℝ) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, dist x y < δ → ‖f y - f x‖ ≤ ε

theorem error (hM : Hypersurface M) (ι : I → M) (ψ : I → E (n+2) → ℝ)
    (hψ : ∀ i, Continuous (ψ i)) {δ : ℝ} (hs : ∀ i, tsupport (ψ i) ⊆ ball (ι i).val δ)
    (h₀ : ∀ i x, 0 ≤ ψ i x) (h₁ : ∀ x ∈ M, ∑ i, ψ i x = 1)
    {f : E (n+2) → ℝ} (hf : Continuous f) {ε : ℝ} (h : Osc M δ ε f) :
    ‖interpolate hM ι ψ hψ f - surfaceL2 hM f hf‖ ≤ ε * ‖surfaceOneL2 hM‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hm : ∀ᵐ x ∂surfaceMeasure M, x ∈ M := ae_restrict_mem hM.1.measurableSet
  filter_upwards [hm,Lp.coeFn_sub (interpolate hM ι ψ hψ f) (surfaceL2 hM f hf),
    interpolate_ae hM ι ψ hψ f,surfaceL2_ae hM f hf,
    surfaceL2_ae hM (fun _ => 1) continuous_const] with x hx he hi hx' hOne
  rw [he, Pi.sub_apply, hi, hx', surfaceOneL2, hOne, norm_one, mul_one]
  have eq : (∑ i, f (ι i).val * ψ i x) - f x = ∑ i, (f (ι i).val - f x) * ψ i x := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h₁ x hx, mul_one]
  rw [eq]
  calc
    _ ≤ ∑ i, ‖(f (ι i).val - f x) * ψ i x‖ := norm_sum_le _ _
    _ ≤ ∑ i, ε * ψ i x := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hz : ψ i x = 0
      · simp [hz]
      have hd := mem_ball.mp (hs i (subset_tsupport (ψ i) hz))
      rw [norm_mul,Real.norm_of_nonneg (h₀ i x)]
      exact mul_le_mul_of_nonneg_right (h x hx _ (ι i).property hd) (h₀ _ _)
    _ = ε := by rw [← Finset.mul_sum, h₁ x hx, mul_one]

end Mesh
end YauGap.Normal
