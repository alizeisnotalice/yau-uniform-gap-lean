module

public import YauGap.Rellich.Compact
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open MeasureTheory Set

namespace YauGap.Resolvent

variable {n : ℕ} {M : Set (E (n + 2))}

/-- Scalar and ambient-vector surface (L^2) spaces, with the sum-of-squares norm on the pair. -/
abbrev ScalarL2 (M : Set (E (n + 2))) := Lp ℝ 2 (surfaceMeasure M)

abbrev VectorL2 (M : Set (E (n + 2))) := Lp (E (n + 2)) 2 (surfaceMeasure M)

abbrev PairL2 (M : Set (E (n + 2))) := WithLp 2 (ScalarL2 M × VectorL2 M)

def fstL (M : Set (E (n + 2))) : PairL2 M →L[ℝ] ScalarL2 M :=
  WithLp.fstL 2 ℝ _ _

/-- The (L^2) pair of a smooth test and its tangential gradient. -/
def smoothPair (hM : Hypersurface M) (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) : PairL2 M :=
  WithLp.toLp 2 (surfaceL2 hM f hf.continuous, surfaceGradientL2 hM f (hf.of_le (by simp)))

@[simp]
theorem smoothPair_fst (hM : Hypersurface M) (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    (smoothPair hM f hf).fst = surfaceL2 hM f hf.continuous :=
  rfl

@[simp]
theorem smoothPair_snd (hM : Hypersurface M) (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    (smoothPair hM f hf).snd = surfaceGradientL2 hM f (hf.of_le (by simp)) :=
  rfl

theorem smoothPair_add (hM : Hypersurface M) {f g : E (n + 2) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    smoothPair hM (fun x => f x + g x) (hf.add hg) = smoothPair hM f hf + smoothPair hM g hg := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact surfaceL2_add hM hf.continuous hg.continuous
  · exact surfaceGradientL2_add hM (hf.of_le (by simp)) (hg.of_le (by simp))

theorem smoothPair_mul (hM : Hypersurface M) {f : E (n + 2) → ℝ}
    (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    smoothPair hM (fun x => c * f x) (contDiff_const.mul hf) = c • smoothPair hM f hf := by
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · exact surfaceL2_mul hM hf.continuous c
  · exact surfaceGradientL2_mul hM (hf.of_le (by simp)) c

/-- The subspace of pairs coming from smooth ambient functions. -/
def smoothGraph (hM : Hypersurface M) : Submodule ℝ (PairL2 M) where
  carrier := {p | ∃ (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f), p = smoothPair hM f hf}
  zero_mem' := by
    refine ⟨fun _ => 0, contDiff_const, ?_⟩
    have h := smoothPair_mul hM (f := fun _ => 0) contDiff_const 0
    simpa only [zero_mul, zero_smul] using h.symm
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨_, hf.add hg, (smoothPair_add hM hf hg).symm⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    exact ⟨_, contDiff_const.mul hf, (smoothPair_mul hM hf c).symm⟩

/-- Closure of the smooth graph in the product Hilbert norm. -/
def graphClosure (hM : Hypersurface M) : Submodule ℝ (PairL2 M) :=
  (smoothGraph hM).topologicalClosure

/-- Closure of the smooth scalar restrictions in surface (L^2). -/
def scalarClosure (hM : Hypersurface M) : Submodule ℝ (ScalarL2 M) :=
  ((smoothGraph hM).map (fstL M).toLinearMap).topologicalClosure

instance graphClosure_complete (hM : Hypersurface M) : CompleteSpace (graphClosure hM) :=
  (smoothGraph hM).isClosed_topologicalClosure.isComplete.completeSpace_coe

instance scalarClosure_complete (hM : Hypersurface M) : CompleteSpace (scalarClosure hM) :=
  ((smoothGraph hM).map (fstL M).toLinearMap).isClosed_topologicalClosure.isComplete.completeSpace_coe

/-- The smooth pair as a vector in the graph closure. -/
def smoothGraphVector (hM : Hypersurface M) (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    graphClosure hM :=
  ⟨smoothPair hM f hf, (smoothGraph hM).le_topologicalClosure ⟨f, hf, rfl⟩⟩

/-- Projection of the graph closure onto the first ambient (L^2) space. -/
def Jambient (hM : Hypersurface M) : graphClosure hM →L[ℝ] ScalarL2 M :=
  (fstL M).comp (graphClosure hM).subtypeL

@[simp]
theorem Jambient_apply (hM : Hypersurface M) (p : graphClosure hM) :
    Jambient hM p = p.val.fst :=
  rfl

theorem Jambient_mem_scalarClosure (hM : Hypersurface M) (p : graphClosure hM) :
    Jambient hM p ∈ scalarClosure hM :=
  image_closure_subset_closure_image (fstL M).continuous ⟨p.val, p.property, rfl⟩

/-- The first-coordinate projection with codomain the closed span of smooth scalar restrictions. -/
def J (hM : Hypersurface M) : graphClosure hM →L[ℝ] scalarClosure hM :=
  (Jambient hM).codRestrict _ (Jambient_mem_scalarClosure hM)

@[simp]
theorem coe_J_apply (hM : Hypersurface M) (p : graphClosure hM) :
    (J hM p).val = p.val.fst :=
  rfl

/-- Smooth restrictions as vectors in their closed scalar subspace. -/
def smoothScalarVector (hM : Hypersurface M) (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    scalarClosure hM :=
  J hM (smoothGraphVector hM f hf)

@[simp]
theorem smoothScalarVector_val (hM : Hypersurface M) (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    (smoothScalarVector hM f hf).val = surfaceL2 hM f hf.continuous :=
  rfl

theorem J_norm_apply_le (hM : Hypersurface M) (p : graphClosure hM) : ‖J hM p‖ ≤ ‖p‖ :=
  WithLp.norm_fst_le (ScalarL2 M) p.val

theorem J_norm_le_one (hM : Hypersurface M) : ‖J hM‖ ≤ 1 :=
  (J hM).opNorm_le_bound zero_le_one (fun p => by simpa only [one_mul] using J_norm_apply_le hM p)

/-- No gradient closability is needed for the first-coordinate projection to have dense range
in the closure of smooth scalar restrictions. -/
theorem denseRange_J (hM : Hypersurface M) : DenseRange (J hM) := by
  intro p
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  have hs : ((smoothGraph hM).map (fstL M).toLinearMap : Set (ScalarL2 M)) ⊆
      (Subtype.val : scalarClosure hM → ScalarL2 M) '' Set.range (J hM) := by
    rintro _ ⟨q, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨smoothScalarVector hM f hf, ⟨smoothGraphVector hM f hf, rfl⟩, rfl⟩
  exact closure_mono hs p.property

set_option maxHeartbeats 700000 in
/-- The compact inclusion supplied by the surface Rellich estimate and the graph norm. -/
theorem isCompactOperator_Jambient (hM : Hypersurface M) : IsCompactOperator (Jambient hM) := by
  refine (isCompactOperator_iff_image_closedBall_subset_compact (Jambient hM).toLinearMap
    (show 0 < (1 : ℝ) by norm_num)).mpr ?_
  refine ⟨closure (Rellich.boundedRestrictions hM 4 4), Rellich.compact_closure_restrictions hM 4 4, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have hpNorm : ‖p.val‖ ≤ 1 := by
    change ‖p‖ ≤ 1
    simpa only [Metric.mem_closedBall, dist_zero_right] using hp
  have hpGraph : p.val ∈ closure (smoothGraph hM : Set (PairL2 M)) := p.property
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨q, hq, hnear⟩ := Metric.mem_closure_iff.mp hpGraph (min ε 1) (lt_min hε zero_lt_one)
  have hnormPQ : ‖q - p.val‖ < 1 := by
    rw [← dist_eq_norm, dist_comm]
    exact hnear.trans_le (min_le_right _ _)
  have hnormQ : ‖q‖ ≤ 2 := by
    calc
      ‖q‖ = ‖q - p.val + p.val‖ := by rw [sub_add_cancel]
      _ ≤ ‖q - p.val‖ + ‖p.val‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  obtain ⟨f, hf, rfl⟩ := hq
  let q := smoothPair hM f hf
  have hfst : ‖q.fst‖ ^ 2 ≤ 4 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) ((WithLp.norm_fst_le (ScalarL2 M) q).trans hnormQ) 2
    exact h.trans (by norm_num)
  have hsnd : ‖q.snd‖ ^ 2 ≤ 4 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) ((WithLp.norm_snd_le (ScalarL2 M) q).trans hnormQ) 2
    exact h.trans (by norm_num)
  refine ⟨q.fst, ⟨f, hf, rfl, ?_, ?_⟩, ?_⟩
  · exact (surfaceL2_norm_sq hM hf.continuous).symm.trans_le hfst
  · exact (surfaceGradientL2_norm_sq hM (hf.of_le (by simp))).symm.trans_le hsnd
  · calc
      dist (Jambient hM p) q.fst ≤ dist p.val q := by
        rw [dist_eq_norm, dist_eq_norm]
        exact WithLp.norm_fst_le (ScalarL2 M) (p.val - q)
      _ < ε := hnear.trans_le (min_le_left _ _)

theorem isCompactOperator_J (hM : Hypersurface M) : IsCompactOperator (J hM) :=
  (isCompactOperator_Jambient hM).codRestrict (Jambient_mem_scalarClosure hM)
    ((smoothGraph hM).map (fstL M).toLinearMap).isClosed_topologicalClosure

end YauGap.Resolvent
