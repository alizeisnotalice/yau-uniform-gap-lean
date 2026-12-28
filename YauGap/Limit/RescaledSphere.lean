module

public import YauGap.Limit.RescaledMetric
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-! # Spherical coordinate charts with an orthonormal central frame -/

@[expose] public noncomputable section

namespace YauGap.Limit

open Filter Set Metric
open scoped Topology ContDiff InnerProductSpace

variable {n m : ℕ}

/-- Inverse stereographic coordinates centered at a prescribed unit
vector and expressed in a prescribed orthonormal tangent frame. -/
def sphericalCoordinateChart (p : YauGap.E m) (A : YauGap.E n →ₗᵢ[ℝ] YauGap.E m)
    (x : YauGap.E n) : YauGap.E m := stereoInvFunAux (-p) (A x)

theorem sphericalCoordinateChart_mem_sphere {p : YauGap.E m} (hp : ‖p‖ = 1)
    {A : YauGap.E n →ₗᵢ[ℝ] YauGap.E m}
    (hA : ∀ x, ⟪p, A x⟫_ℝ = 0) (x : YauGap.E n) :
    sphericalCoordinateChart p A x ∈ sphere (0 : YauGap.E m) 1 := by
  apply stereoInvFunAux_mem (by simpa using hp)
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_neg_right, real_inner_comm p (A x), hA x, neg_zero]

theorem sphericalCoordinateChart_zero (p : YauGap.E m)
    (A : YauGap.E n →ₗᵢ[ℝ] YauGap.E m) :
    sphericalCoordinateChart p A 0 = p := by
  simp [sphericalCoordinateChart]

theorem contDiff_sphericalCoordinateChart (p : YauGap.E m)
    (A : YauGap.E n →ₗᵢ[ℝ] YauGap.E m) :
    ContDiff ℝ ∞ (sphericalCoordinateChart p A) :=
  (contDiff_stereoInvFunAux (v := -p)).comp A.toContinuousLinearMap.contDiff

theorem hasFDerivAt_sphericalCoordinateChart_zero (p : YauGap.E m)
    (A : YauGap.E n →ₗᵢ[ℝ] YauGap.E m) :
    HasFDerivAt (sphericalCoordinateChart p A) A.toContinuousLinearMap 0 := by
  have h : HasFDerivAt (stereoInvFunAux (-p)) (ContinuousLinearMap.id ℝ (YauGap.E m))
      (A.toContinuousLinearMap 0) := by
    simpa using hasFDerivAt_stereoInvFunAux (-p)
  change HasFDerivAt (stereoInvFunAux (-p) ∘ ⇑A.toContinuousLinearMap)
    A.toContinuousLinearMap 0
  simpa only [ContinuousLinearMap.id_comp] using
    h.comp 0 A.toContinuousLinearMap.hasFDerivAt

theorem sphericalCoordinateChart_gram_zero (p : YauGap.E m)
    (A : YauGap.E n →ₗᵢ[ℝ] YauGap.E m) :
    YauGap.Area.chartGram (sphericalCoordinateChart p A) 0 = 1 := by
  classical
  ext i j
  simp only [YauGap.Area.chartGram, (hasFDerivAt_sphericalCoordinateChart_zero p A).fderiv,
    Matrix.gram_apply, LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.inner_map_map]
  simpa only [Matrix.one_apply] using
    (orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal i j)

theorem sphericalCoordinateChart_rescaled_jacobian (p : YauGap.E m)
    (A : YauGap.E n →ₗᵢ[ℝ] YauGap.E m)
    {K : Set (YauGap.E n)} (hK : Bornology.IsBounded K)
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    TendstoUniformlyOn (fun i x => YauGap.Area.jacobian (sphericalCoordinateChart p A)
      (r i • x)) (fun _ => 1) atTop K :=
  rescaled_chartJacobian_tendsto
    ((contDiff_sphericalCoordinateChart p A).of_le (by simp)).contDiffAt
    (sphericalCoordinateChart_gram_zero p A) hK hr

/-- Applying an ambient rotation to the chart preserves its entire metric
and volume density. Consequently the metric estimates apply to moving
centers by using a rotated orthonormal frame. -/
theorem chartGram_comp_isometry {k : ℕ} {X : YauGap.E n → YauGap.E m}
    (hX : Differentiable ℝ X) (B : YauGap.E m →ₗᵢ[ℝ] YauGap.E k) (x : YauGap.E n) :
    YauGap.Area.chartGram (B ∘ X) x = YauGap.Area.chartGram X x := by
  have hD : fderiv ℝ (B ∘ X) x = B.toContinuousLinearMap ∘L fderiv ℝ X x :=
    (B.toContinuousLinearMap.hasFDerivAt.comp x (hX x).hasFDerivAt).fderiv
  ext i j
  simp only [YauGap.Area.chartGram, Matrix.gram_apply, hD, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.inner_map_map]

theorem sphericalCoordinateChart_comp_isometry {k : ℕ} (p : YauGap.E m)
    (A : YauGap.E n →ₗᵢ[ℝ] YauGap.E m) (B : YauGap.E m →ₗᵢ[ℝ] YauGap.E k) :
    B ∘ sphericalCoordinateChart p A = sphericalCoordinateChart (B p) (B.comp A) := by
  funext x
  simp [sphericalCoordinateChart]

end YauGap.Limit
