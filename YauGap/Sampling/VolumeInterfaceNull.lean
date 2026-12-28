module

public import YauGap.Definitions
public import YauGap.Sampling.VolumeSphereGrowth
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory MeasureTheory.Measure Metric Set
open scoped ContDiff MeasureTheory

/-- A smooth embedded hypersurface has zero ambient spherical volume.
The proof covers it by finitely many genuine regular patches and uses
the nullity of the higher-dimensional Hausdorff measure on each chart
domain. -/
theorem euclideanHausdorffMeasure_hypersurface_eq_zero {n : ℕ} {M : Set (YauGap.E (n + 2))}
    (hM : YauGap.Hypersurface M) : (μHE[n + 1] : Measure (YauGap.E (n + 2))) M = 0 := by
  classical
  have h_atlas (x : M) : ∃ (U : Set (YauGap.E n)) (X : YauGap.E n → YauGap.E (n + 2))
      (V : Set (YauGap.E (n + 2))), IsOpen V ∧ x.1 ∈ V ∧
      ContDiffOn ℝ ∞ X U ∧ X '' U = M ∩ V := by
    obtain ⟨U, X, hpatch, hx⟩ := hM.2.2.2.1 x x.2
    obtain ⟨V, ho, hv⟩ := hpatch.2.2.2.2
    exact ⟨U, X, V, ho, (hv ▸ hx).2, hpatch.2.1, hv⟩
  choose U X V hV h_in h_smooth h_img using h_atlas
  have h_cover : M ⊆ ⋃ x : M, V x := fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, h_in ⟨x, hx⟩⟩
  obtain ⟨I, hI⟩ := hM.1.elim_finite_subcover V hV h_cover
  have h_Msub : M ⊆ ⋃ i : I, M ∩ V i.1 := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hI hx)
    obtain ⟨hiI, hxi⟩ := mem_iUnion.1 hi
    exact mem_iUnion.2 ⟨⟨i, hiI⟩, hx, hxi⟩
  have h_dim : (Module.finrank ℝ (YauGap.E n) : ℝ) < (n : ℝ) + 1 := by
    rw [finrank_euclideanSpace_fin]
    linarith
  have h_null : (μH[(n : ℝ) + 1] : Measure (YauGap.E n)) = 0 :=
    Real.hausdorffMeasure_of_finrank_lt h_dim
  have h_each (i : I) : (μH[(n : ℝ) + 1] : Measure (YauGap.E (n + 2))) (M ∩ V i.1) = 0 := by
    rw [← h_img i.1]
    apply ((h_smooth i.1).differentiableOn (by simp)).hausdorffMeasure_image_eq_zero (by positivity)
    simp [h_null]
  have h_total : (μH[(n : ℝ) + 1] : Measure (YauGap.E (n + 2))) M = 0 :=
    measure_mono_null h_Msub (measure_iUnion_null h_each)
  simp only [Measure.euclideanHausdorffMeasure_def, smul_apply, Nat.cast_add, Nat.cast_one,
    h_total, smul_zero]

/-- The same interface nullity on the sphere subtype used by the
weighted integration and collar approximation. -/
theorem samplingSphereVolume_hypersurface_preimage_eq_zero {n : ℕ} {M : Set (YauGap.E (n + 2))}
    (hM : YauGap.Hypersurface M) :
    samplingSphereVolume (F := YauGap.E (n + 2)) (n + 1)
      ((Subtype.val : sphere (0 : YauGap.E (n + 2)) 1 → YauGap.E (n + 2)) ⁻¹' M) = 0 := by
  rw [samplingSphereVolume, comap_subtypeVal_apply isClosed_sphere.measurableSet]
  exact measure_mono_null (by
    rintro _ ⟨x, hx, rfl⟩
    exact hx) (euclideanHausdorffMeasure_hypersurface_eq_zero hM)

end YauGap.Sampling
