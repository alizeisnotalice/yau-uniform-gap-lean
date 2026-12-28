module

public import YauGap.Rotation.ProjectorVariance
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open MeasureTheory MeasureTheory.Measure Finset Real Filter
open scoped InnerProductSpace

namespace YauGap.Rotation

noncomputable section

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Euclidean coordinates of the actual normal projector `ν ⊗ ν`. The
Euclidean norm of the entry array is the Hilbert–Schmidt norm. -/
def normalProjectorMatrix (b : OrthonormalBasis ι ℝ F) (ν : F) :
    EuclideanSpace ℝ (ι × ι) :=
  WithLp.toLp 2 (fun ij ↦ b.repr ν ij.1 * b.repr ν ij.2)

@[simp]
theorem normalProjectorMatrix_apply (b : OrthonormalBasis ι ℝ F) (ν : F) (i j : ι) :
    normalProjectorMatrix b ν (i, j) = b.repr ν i * b.repr ν j := rfl

@[simp]
theorem normalProjectorMatrix_neg (b : OrthonormalBasis ι ℝ F) (ν : F) :
    normalProjectorMatrix b (-ν) = normalProjectorMatrix b ν := by
  ext ⟨i, j⟩
  simp [normalProjectorMatrix_apply]

/-- The scalar product of actual rank-one normal projectors is the
square of the scalar product of their generating normals. -/
theorem inner_normalProjectorMatrix (b : OrthonormalBasis ι ℝ F) (u v : F) :
    ⟪normalProjectorMatrix b u, normalProjectorMatrix b v⟫_ℝ = ⟪u, v⟫_ℝ ^ 2 := by
  classical
  rw [← b.repr.inner_map_map u v, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [normalProjectorMatrix_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  rw [pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem norm_normalProjectorMatrix (b : OrthonormalBasis ι ℝ F) {v : F} (hv : ‖v‖ = 1) :
    ‖normalProjectorMatrix b v‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq, inner_normalProjectorMatrix, real_inner_self_eq_norm_sq, hv]
  norm_num

/-- Exact relation between the angular sine squared and projector difference
in the ambient matrix norm appearing in the pair estimate. -/
theorem normalProjectorMatrix_dist_sq (b : OrthonormalBasis ι ℝ F) {u v : F}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖normalProjectorMatrix b u - normalProjectorMatrix b v‖ ^ 2 = 2 * (1 - ⟪u, v⟫_ℝ ^ 2) := by
  rw [norm_sub_sq_real, norm_normalProjectorMatrix b hu, norm_normalProjectorMatrix b hv,
    inner_normalProjectorMatrix]
  ring

variable {X : Type*} [MeasurableSpace X]

/-- A matrix coordinate commutes with taking the genuine patch mean. -/
theorem projectorMean_matrix_entry (μ : Measure X) {P : X → EuclideanSpace ℝ (ι × ι)}
    (hP : Integrable P μ) (i j : ι) :
    projectorMean μ P (i, j) = projectorMean μ (fun x ↦ P x (i, j)) := by
  let L := EuclideanSpace.proj (𝕜 := ℝ) (i, j)
  change L (projectorMean μ P) = projectorMean μ (fun x ↦ L (P x))
  unfold projectorMean
  rw [map_smul, L.integral_comp_comm hP]

/-- Coordinate variance is bounded by the full matrix variance used to mark
discarded balls. The mean is the actual coordinate of the patch mean. -/
theorem projectorVariance_matrix_entry_le (μ : Measure X) [IsFiniteMeasure μ]
    {P : X → EuclideanSpace ℝ (ι × ι)} (hP : MemLp P 2 μ) (i j : ι) :
    projectorVariance μ (fun x ↦ P x (i, j)) ≤ projectorVariance μ P := by
  have hp : Integrable P μ := hP.integrable (by norm_num)
  have hZ : MemLp (fun x ↦ P x - projectorMean μ P) 2 μ := hP.sub (memLp_const _)
  unfold projectorVariance
  rw [← projectorMean_matrix_entry μ hp i j]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (hZ.integrable_norm_pow (by decide))
  apply Eventually.of_forall
  intro x
  exact pow_le_pow_left₀ (norm_nonneg _)
    (PiLp.norm_apply_le (P x - projectorMean μ P) (i, j)) 2

end

end YauGap.Rotation
