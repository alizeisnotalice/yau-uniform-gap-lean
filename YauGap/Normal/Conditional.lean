module

public import YauGap.Normal.Coupling
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # The normal resolvent as a conditional expectation

Under the symmetric joint law the first-coordinate lift of Pu is the
conditional expectation of the second-coordinate lift of u. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace

namespace YauGap.Normal

open Resolvent

variable {n : ℕ} {M : Set (E (n+2))} {hM : Hypersurface M}
  {P : ScalarL2 M →L[ℝ] ScalarL2 M} {π : Measure (E (n+2) × E (n+2))}

abbrev firstCoord (X : Type) [MeasurableSpace X] :=
  MeasurableSpace.comap (Prod.fst : X × X → X) (inferInstance : MeasurableSpace X)

namespace ContinuousJoint

theorem integral_preimage (h : ContinuousJoint hM P π) (v : ScalarL2 M)
    {s : Set (E (n+2))} (hs : MeasurableSet s) :
    (∫ z in Prod.fst ⁻¹' s, P v z.1 ∂π) = ∫ z in Prod.fst ⁻¹' s, v z.2 ∂π := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hsm : AEStronglyMeasurable (P v) (π.map Prod.fst) := (Lp.stronglyMeasurable (P v)).aestronglyMeasurable
  have ht := h.pair_ae (indicatorConstLp 2 hs.nullMeasurableSet
    (measure_ne_top (surfaceMeasure M) s) (1:ℝ)) v indicatorConstLp_coeFn EventuallyEq.rfl
  rw [L2.inner_indicatorConstLp_one] at ht
  rw [← setIntegral_map hs hsm measurable_fst.aemeasurable,h.left,← ht,
    ← integral_indicator (measurable_fst hs)]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z.1 ∈ s
  · simp [hz]
  · simp [hz]

theorem conditional (h : ContinuousJoint hM P π) [IsFiniteMeasure π] (v : ScalarL2 M) :
    P v ∘ Prod.fst =ᵐ[π] π[v ∘ Prod.snd | firstCoord (E (n+2))] := by
  have hi := ((Lp.memLp v).comp_measurePreserving h.snd).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hj := ((Lp.memLp (P v)).comp_measurePreserving h.fst).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hm : firstCoord (E (n+2)) ≤ (inferInstance : MeasurableSpace (E (n+2) × E (n+2))) := measurable_fst.comap_le
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hi
    (fun _ _ _ => hj.integrableOn) ?_
    ((Lp.stronglyMeasurable (P v)).comp_measurable (comap_measurable Prod.fst)).aestronglyMeasurable
  rintro _ ⟨s,hs,rfl⟩ _
  exact h.integral_preimage v hs

end ContinuousJoint

theorem Markov.lp_contract (h : Markov hM P) (v : ScalarL2 M)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (P v) p (surfaceMeasure M) ≤ eLpNorm v p (surfaceMeasure M) := by
  obtain ⟨π,hπ,h⟩ := h.continuous_joint
  rw [← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (P v)) h.fst,
    ← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable v) h.snd,
    eLpNorm_congr_ae (h.conditional v)]
  exact eLpNorm_condExp_le_eLpNorm _ hp

end YauGap.Normal
