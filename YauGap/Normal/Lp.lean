module

public import YauGap.Normal.Conditional

/-! # Linear contraction on every Lᵖ space, including both endpoints -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace

namespace YauGap.Normal

open Resolvent

variable {n : ℕ} {M : Set (E (n+2))} {hM : Hypersurface M}
  {P : ScalarL2 M →L[ℝ] ScalarL2 M} {π : Measure (E (n+2) × E (n+2))}
  {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]

namespace ContinuousJoint

theorem lift_exists (h : ContinuousJoint hM P π) (u : Lp ℝ p (surfaceMeasure M)) :
    ∃ v : Lp ℝ p (surfaceMeasure M),
      v ∘ Prod.fst =ᵐ[π] π[u ∘ Prod.snd | firstCoord (E (n+2))] := by
  have hm : StronglyMeasurable[firstCoord (E (n+2))]
      (π[u ∘ Prod.snd | firstCoord (E (n+2))]) := stronglyMeasurable_condExp
  obtain ⟨g,hg,he⟩ := hm.exists_eq_measurable_comp
  have hm' : MemLp (π[u ∘ Prod.snd | firstCoord (E (n+2))]) p π :=
    ((Lp.memLp u).comp_measurePreserving h.snd).condExp hp.out
  rw [he] at hm' ⊢
  have hg' : MemLp g p (surfaceMeasure M) := by
    rw [← h.left]
    exact (memLp_map_measure_iff hg.aestronglyMeasurable measurable_fst.aemeasurable).mpr hm'
  exact ⟨hg'.toLp g,h.fst.quasiMeasurePreserving.ae_eq_comp hg'.coeFn_toLp⟩

def lift (h : ContinuousJoint hM P π) (u : Lp ℝ p (surfaceMeasure M)) :=
  (h.lift_exists u).choose

theorem lift_spec (h : ContinuousJoint hM P π) (u : Lp ℝ p (surfaceMeasure M)) :
    h.lift u ∘ Prod.fst =ᵐ[π] π[u ∘ Prod.snd | firstCoord (E (n+2))] :=
  (h.lift_exists u).choose_spec

theorem lift_ext (h : ContinuousJoint hM P π) {u v : Lp ℝ p (surfaceMeasure M)}
    (he : u ∘ Prod.fst =ᵐ[π] v ∘ Prod.fst) : u = v := by
  apply (Lp.isometry_compMeasurePreserving (E := ℝ) (p := p) h.fst).injective
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving u h.fst).trans
    (he.trans (Lp.coeFn_compMeasurePreserving v h.fst).symm)

theorem lift_add (h : ContinuousJoint hM P π) [IsFiniteMeasure π]
    (u v : Lp ℝ p (surfaceMeasure M)) : h.lift (u + v) = h.lift u + h.lift v := by
  apply h.lift_ext
  have hu := ((Lp.memLp u).comp_measurePreserving h.snd).integrable hp.out
  have hv := ((Lp.memLp v).comp_measurePreserving h.snd).integrable hp.out
  refine (h.lift_spec _).trans ((condExp_congr_ae
    (h.snd.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add u v))).trans ?_)
  refine (condExp_add hu hv _).trans ?_
  exact ((h.lift_spec u).symm.add (h.lift_spec v).symm).trans
    (h.fst.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add (h.lift u) (h.lift v))).symm

theorem lift_smul (h : ContinuousJoint hM P π)
    (c : ℝ) (u : Lp ℝ p (surfaceMeasure M)) : h.lift (c • u) = c • h.lift u := by
  apply h.lift_ext
  refine (h.lift_spec _).trans ((condExp_congr_ae
    (h.snd.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c u))).trans ?_)
  refine (condExp_smul c (u ∘ Prod.snd) _).trans ?_
  exact ((h.lift_spec u).symm.const_smul c).trans
    (h.fst.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c (h.lift u))).symm

theorem lift_norm (h : ContinuousJoint hM P π) (u : Lp ℝ p (surfaceMeasure M)) :
    ‖h.lift u‖ ≤ ‖u‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
  rw [← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (h.lift u)) h.fst,
    ← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable u) h.snd,
    eLpNorm_congr_ae (h.lift_spec u)]
  exact eLpNorm_condExp_le_eLpNorm _ hp.out

theorem lift_agrees (h : ContinuousJoint hM P π) [IsFiniteMeasure π]
    (u : Lp ℝ p (surfaceMeasure M)) (v : ScalarL2 M)
    (he : u =ᵐ[surfaceMeasure M] v) : h.lift u =ᵐ[surfaceMeasure M] P v := by
  have h1 : h.lift u ∘ Prod.fst =ᵐ[π] P v ∘ Prod.fst :=
    (h.lift_spec u).trans ((condExp_congr_ae (h.snd.quasiMeasurePreserving.ae_eq_comp he)).trans
      (h.conditional v).symm)
  have h2 : ∀ᵐ x ∂π.map Prod.fst, h.lift u x = P v x :=
    (ae_map_iff measurable_fst.aemeasurable
      (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
        (Lp.stronglyMeasurable _).measurable)).mpr h1
  rwa [h.left] at h2

end ContinuousJoint

theorem Markov.lp_extension (h : Markov hM P) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ Q : Lp ℝ p (surfaceMeasure M) →L[ℝ] Lp ℝ p (surfaceMeasure M),
      (∀ u, ‖Q u‖ ≤ ‖u‖) ∧
      ∀ (u : Lp ℝ p (surfaceMeasure M)) (v : ScalarL2 M),
        u =ᵐ[surfaceMeasure M] v → Q u =ᵐ[surfaceMeasure M] P v := by
  obtain ⟨π,hπ,h⟩ := h.continuous_joint
  let T : Lp ℝ p (surfaceMeasure M) →ₗ[ℝ] Lp ℝ p (surfaceMeasure M) :=
    { toFun := h.lift
      map_add' := h.lift_add
      map_smul' := h.lift_smul }
  have hT (u) : ‖T u‖ ≤ 1 * ‖u‖ := by rw [one_mul]; exact h.lift_norm u
  exact ⟨T.mkContinuous 1 hT,h.lift_norm,h.lift_agrees⟩

end YauGap.Normal
