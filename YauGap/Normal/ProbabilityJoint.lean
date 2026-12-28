module

public import YauGap.Normal.Coupling

/-! # Symmetric probability coupling of a surface Markov operator -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology InnerProductSpace ContDiff

namespace YauGap.Normal

open Resolvent Intrinsic

variable {n : ℕ} {M : Set (E (n+2))} {hM : Hypersurface M}
  {P : ScalarL2 M →L[ℝ] ScalarL2 M}

theorem area_probability (hM : Hypersurface M) : IsProbabilityMeasure (areaProbability M) := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  constructor
  rw [areaProbability,smul_apply,smul_eq_mul,ENNReal.ofReal_inv_of_pos (area_pos hM),
    area,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.inv_mul_cancel (surfaceMeasure_pos hM).ne' (measure_ne_top _ _)

theorem Markov.probability_joint (h : Markov hM P) :
    ∃ π : Measure (E (n+2) × E (n+2)), IsProbabilityMeasure π ∧
      π.map Prod.fst = areaProbability M ∧ π.map Prod.snd = areaProbability M ∧
      π.map Prod.swap = π ∧
      ∀ (u v : ScalarL2 M) (f g : E (n+2) → ℝ),
        u =ᵐ[surfaceMeasure M] f → v =ᵐ[surfaceMeasure M] g →
        (∫ z, f z.1 * g z.2 ∂π) = ⟪u,P v⟫_ℝ / area M := by
  obtain ⟨π,_,hπ⟩ := h.continuous_joint
  let c := ENNReal.ofReal (area M)⁻¹
  have hf : (c • π).map Prod.fst = areaProbability M := by
    rw [Measure.map_smul c measurable_fst.aemeasurable,hπ.left]
    rfl
  refine ⟨c • π,?_,hf,?_,?_,?_⟩
  · constructor
    have h1 := (area_probability hM).measure_univ
    rw [← hf,Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ] at h1
    exact h1
  · rw [Measure.map_smul c measurable_snd.aemeasurable,hπ.right]
    rfl
  · rw [Measure.map_smul c measurable_swap.aemeasurable,hπ.symm]
  · intro u v f g hu hv
    rw [integral_smul_measure,hπ.pair_ae u v hu hv,smul_eq_mul,div_eq_mul_inv,
      mul_comm,show c.toReal = (area M)⁻¹ from ENNReal.toReal_ofReal
        (inv_nonneg.mpr (area_pos hM).le)]

end YauGap.Normal
