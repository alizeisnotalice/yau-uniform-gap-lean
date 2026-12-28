module

public import YauGap.Normal.Joint
public import YauGap.Intrinsic.NormalizeCutoff

/-! # The Markov coupling on all square-integrable representatives -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology InnerProductSpace ContDiff

namespace YauGap.Normal

open Resolvent Intrinsic

variable {n : ℕ} {M : Set (E (n+2))} {hM : Hypersurface M}
  {P : ScalarL2 M →L[ℝ] ScalarL2 M} {π : Measure (E (n+2) × E (n+2))}

namespace ContinuousJoint

theorem fst (h : ContinuousJoint hM P π) :
    MeasurePreserving Prod.fst π (surfaceMeasure M) := ⟨measurable_fst,h.left⟩

theorem snd (h : ContinuousJoint hM P π) :
    MeasurePreserving Prod.snd π (surfaceMeasure M) := ⟨measurable_snd,h.right⟩

theorem product_test (h : ContinuousJoint hM P π) (u v : ScalarL2 M)
    {f g : E (n+2) → ℝ} (hf : u =ᵐ[surfaceMeasure M] f) (hg : v =ᵐ[surfaceMeasure M] g) :
    ⟪Lp.compMeasurePreserving Prod.fst h.fst u,Lp.compMeasurePreserving Prod.snd h.snd v⟫_ℝ =
      ∫ z, f z.1 * g z.2 ∂π := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(Lp.coeFn_compMeasurePreserving u h.fst).trans
    (h.fst.quasiMeasurePreserving.ae_eq_comp hf),
    (Lp.coeFn_compMeasurePreserving v h.snd).trans
    (h.snd.quasiMeasurePreserving.ae_eq_comp hg)] with z hu hv
  rw [hu,hv,Real.inner_apply]
  rfl

theorem inner_pair (h : ContinuousJoint hM P π) (u v : ScalarL2 M) :
    ⟪Lp.compMeasurePreserving Prod.fst h.fst u,Lp.compMeasurePreserving Prod.snd h.snd v⟫_ℝ =
      ⟪u,P v⟫_ℝ := by
  let μ := surfaceMeasure M
  let : IsFiniteMeasure μ := surfaceMeasure_finite hM.1 hM.2.2.2.1
  let A : SchwartzMap (E (n+2)) ℝ →L[ℝ] ScalarL2 M := SchwartzMap.toLpCLM ℝ ℝ 2 μ
  have hd : DenseRange A := SchwartzMap.denseRange_toLpCLM (μ := μ) (by simp : (2:ℝ≥0∞) ≠ ⊤)
  have hc : Continuous (Lp.compMeasurePreserving Prod.fst h.fst : ScalarL2 M → Lp ℝ 2 π) :=
    (Lp.isometry_compMeasurePreserving h.fst).continuous
  have hc' : Continuous (Lp.compMeasurePreserving Prod.snd h.snd : ScalarL2 M → Lp ℝ 2 π) :=
    (Lp.isometry_compMeasurePreserving h.snd).continuous
  refine hd.induction_on₂ (p := fun a b => ⟪Lp.compMeasurePreserving Prod.fst h.fst a,
    Lp.compMeasurePreserving Prod.snd h.snd b⟫_ℝ = ⟪a,P b⟫_ℝ)
    (isClosed_eq ((hc.comp continuous_fst).inner (hc'.comp continuous_snd))
      (continuous_fst.inner (P.continuous.comp continuous_snd))) ?_ u v
  have eq (f : SchwartzMap (E (n+2)) ℝ) : A f = surfaceL2 hM f f.continuous := by
    apply Lp.ext
    exact (f.coeFn_toLp (p := 2) (by simp) μ).trans (surfaceL2_ae hM f f.continuous).symm
  intro f g
  rw [eq f,eq g,h.product_test _ _ (surfaceL2_ae hM f f.continuous)
    (surfaceL2_ae hM g g.continuous)]
  exact h.pair _ _ f.continuous g.continuous

theorem pair_ae (h : ContinuousJoint hM P π) (u v : ScalarL2 M)
    {f g : E (n+2) → ℝ} (hf : u =ᵐ[surfaceMeasure M] f) (hg : v =ᵐ[surfaceMeasure M] g) :
    (∫ z, f z.1 * g z.2 ∂π) = ⟪u,P v⟫_ℝ :=
  (h.product_test u v hf hg).symm.trans (h.inner_pair u v)

end ContinuousJoint
end YauGap.Normal
