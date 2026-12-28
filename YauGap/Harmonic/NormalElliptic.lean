module

public import YauGap.Harmonic.NormalBootstrap

/-! # Normal derivatives from a uniformly nondegenerate normal coefficient -/

@[expose] public noncomputable section

open scoped BigOperators ContDiff Distributions MeasureTheory
open Filter MeasureTheory Set TopologicalSpace

namespace YauGap.Harmonic

open Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {W : Opens E} {μ : Measure E} [IsLocallyFiniteMeasure μ]

theorem distributionMultiply_congr {a b : E → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (he : EqOn a b W) (T : ScalarDistribution W) :
    distributionMultiply a T = distributionMultiply b T := by
  ext φ
  simp only [Distribution.smulLeftCLM_apply_apply]
  congr 1
  ext x
  rw [TestFunction.smulLeftCLM_apply_apply ha, TestFunction.smulLeftCLM_apply_apply hb]
  by_cases hx : x ∈ W
  · rw [he hx]
  · have hφ : φ x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hh => hx (φ.tsupport_subset hh))
    simp [hφ]

theorem distributionMultiply_one (T : ScalarDistribution W) :
    distributionMultiply 1 T = T := by
  ext φ
  simp only [Distribution.smulLeftCLM_apply_apply]
  congr 1
  ext x
  have hc : ContDiff ℝ ∞ (1 : E → ℝ) := contDiff_const
  exact (TestFunction.smulLeftCLM_apply_apply hc φ x).trans (one_mul _)

/-- In divergence form, all missing normal derivatives follow from tangential
regularity of the value and first normal derivative. -/
theorem normalL2_of_divergence_form (hW : IsCompact (closure (W : Set E)))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (dirs : ι → E) (i₀ : ι) (V : Set E)
    (hV : ∀ i ≠ i₀, dirs i ∈ V) (T : ScalarDistribution W)
    (hT : TangentialL2 μ V T)
    (hν : TangentialL2 μ V (distributionDerivative (dirs i₀) T))
    (a : ι → ι → E → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (b : E → ℝ) (hb : ContDiff ℝ ∞ b) (hab : EqOn (a i₀ i₀ * b) 1 W)
    (hPDE : (∑ i, ∑ j, distributionDerivative (dirs i)
      (distributionMultiply (a i j) (distributionDerivative (dirs j) T))) = 0) :
    ∀ k, NormalL2 μ V (dirs i₀) k T := by
  let D := fun i => distributionDerivative (U := W) (dirs i)
  let F : ι × ι → ScalarDistribution W := fun ij =>
    distributionMultiply (a ij.1 ij.2) (D ij.1 (D ij.2 T))
  let G : ι × ι → ScalarDistribution W := fun ij =>
    distributionMultiply (directionalDerivative (a ij.1 ij.2) (dirs ij.1)) (D ij.2 T)
  let Q := (Finset.univ : Finset (ι × ι)).erase (i₀,i₀)
  have h' : (∑ ij, F ij) + ∑ ij, G ij = 0 := by
    simpa only [distributionDerivative_multiply _ (ha _ _), Fintype.sum_prod_type,
      Finset.sum_add_distrib, F, G, D] using hPDE
  have h0 := Finset.sum_erase_add (s := (Finset.univ : Finset (ι × ι))) F
    (Finset.mem_univ (i₀,i₀))
  change (∑ ij ∈ Q, F ij) + F (i₀,i₀) = ∑ ij, F ij at h0
  have hx : F (i₀,i₀) = -(∑ ij ∈ Q, F ij) - ∑ ij, G ij := by
    rw [← h0] at h'
    have he : F (i₀,i₀) + ((∑ ij ∈ Q, F ij) + ∑ ij, G ij) = 0 := by
      calc
        _ = (∑ ij ∈ Q, F ij) + F (i₀,i₀) + ∑ ij, G ij := by abel
        _ = 0 := h'
    rw [eq_neg_of_add_eq_zero_left he]
    abel
  have hX : D i₀ (D i₀ T) = (∑ ij ∈ Q, distributionMultiply (-b) (F ij)) +
      ∑ ij, distributionMultiply (-b) (G ij) := by
    have H := congrArg (distributionMultiply b) hx
    change distributionMultiply b (distributionMultiply (a i₀ i₀) (D i₀ (D i₀ T))) = _ at H
    rw [Distribution.smulLeftCLM_smulLeftCLM_apply (ha i₀ i₀) hb] at H
    have hc : ContDiff ℝ ∞ (a i₀ i₀ * b) := (ha i₀ i₀).mul hb
    have hc1 : ContDiff ℝ ∞ (1 : E → ℝ) := contDiff_const
    rw [distributionMultiply_congr hc hc1 hab (D i₀ (D i₀ T)), distributionMultiply_one] at H
    rw [H]
    simp only [distributionMultiply, Distribution.smulLeftCLM_neg hb, map_sub, map_neg,
      _root_.neg_apply, map_sum, Finset.sum_neg_distrib]
    abel
  have hstep : ∀ k, NormalL2 μ V (dirs i₀) (k+1) T := by
    intro k
    induction k with
    | zero => exact ⟨hT, hν⟩
    | succ k ih =>
      refine ⟨hT, hν, ?_⟩
      change NormalL2 μ V (dirs i₀) k (D i₀ (D i₀ T))
      rw [hX]
      have hp (j : ι) : NormalL2 μ V (dirs i₀) k (D j T) := by
        by_cases hj : j = i₀
        · subst j
          exact ih.2
        · exact ih.prev.derivative (hV j hj)
      apply NormalL2.add
      · apply normalL2_sum
        intro ij hij
        apply NormalL2.multiply _ hW hb.neg
        apply NormalL2.multiply _ hW (ha ij.1 ij.2)
        change NormalL2 μ V (dirs i₀) k (D ij.1 (D ij.2 T))
        by_cases hi : ij.1 = i₀
        · have hj : ij.2 ≠ i₀ := fun hh =>
            (Finset.mem_erase.mp hij).1 (Prod.ext hi hh)
          rw [distributionDerivative_comm (dirs ij.1) (dirs ij.2)]
          exact (hp ij.1).derivative (hV ij.2 hj)
        · exact (hp ij.2).derivative (hV ij.1 hi)
      · apply normalL2_sum
        intro ij _
        exact ((hp ij.2).multiply hW (continuousDiff_directionalDerivative
          (ha ij.1 ij.2) _)).multiply hW hb.neg
  exact fun k => (hstep k).prev

end YauGap.Harmonic
