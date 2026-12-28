module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! # Riemannian conormals in the Euclidean rank-one jump tests -/

@[expose] public noncomputable section

namespace YauGap.Limit

open Filter Metric MeasureTheory NormedSpace
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A coordinate conormal yields a Euclidean unit vector. A fixed choice at
zero makes it a map on the whole measurable ambient space, including the
points outside the interface. -/
def unitConormal (e : sphere (0 : E) 1) (u : E) : sphere (0 : E) 1 := by
  classical
  refine ⟨if u = 0 then e.val else normalize u, ?_⟩
  split_ifs with h
  · exact e.property
  · exact mem_sphere_zero_iff_norm.mpr (norm_normalize h)

theorem measurable_unitConormal [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (e : sphere (0 : E) 1) : Measurable (unitConormal e) := by
  classical
  apply Measurable.subtype_mk
  have hn : Measurable (normalize : E → E) := by
    exact measurable_id.norm.inv.smul measurable_id
  have he : Measurable (fun u : E => if u = 0 then e.val else normalize u) :=
    Measurable.piecewise (measurableSet_singleton 0) measurable_const hn
  exact he

/-- The coordinate conormal contributes its squared Euclidean length to a
rank-one Hessian test. The identity holds wherever the area is sampled. -/
theorem inner_sq_eq_norm_sq_mul_inner_unitConormal_sq
    (e : sphere (0 : E) 1) (u v : E) :
    ⟪v, u⟫_ℝ ^ 2 = ‖u‖ ^ 2 * ⟪v, (unitConormal e u).val⟫_ℝ ^ 2 := by
  by_cases hu : u = 0
  · simp [hu]
  · have h := congrArg (fun q : E => ⟪v, q⟫_ℝ) (norm_smul_normalize u)
    rw [real_inner_smul_right] at h
    simp only [unitConormal, ite_eq_right hu]
    rw [← h, mul_pow]

/-- When the Euclidean conormal length and the Riemannian volume density
both approach one, the coordinate conversion of the jump coefficient
approaches one uniformly. -/
theorem tendstoUniformlyOn_jump_density_ratio {Z : Type*} {K : Set Z}
    {a J : ℕ → Z → ℝ}
    (ha : TendstoUniformlyOn a (fun _ => 1) atTop K)
    (hJ : TendstoUniformlyOn J (fun _ => 1) atTop K) :
    TendstoUniformlyOn (fun i z => a i z ^ 2 / J i z) (fun _ => 1) atTop K := by
  have hC : ContinuousAt (fun p : ℝ × ℝ => p.1 ^ 2 / p.2) (1, 1) :=
    (continuous_fst.continuousAt.pow 2).div continuous_snd.continuousAt one_ne_zero
  rw [Metric.tendstoUniformlyOn_iff] at ha hJ ⊢
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hC ε hε
  filter_upwards [ha δ hδ, hJ δ hδ] with i hi hj z hz
  rw [dist_comm]
  have hcoord : dist (a i z, J i z) ((1, 1) : ℝ × ℝ) < δ := by
    rw [dist_comm, Prod.dist_eq, max_lt_iff]
    exact ⟨hi z hz, hj z hz⟩
  simpa using hnear hcoord


/-- A unit normal in the spherical tangent plane pulls back to a nearly
unit Euclidean conormal whenever the chart differential is nearly
isometric. The estimate is independent of the orientation. -/
theorem abs_norm_adjoint_normal_sub_one_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (A A₀ : E →L[ℝ] F) (hA₀ : ∀ u : E, ‖A₀ u‖ = ‖u‖)
    (N : F) (hN : ‖N‖ = 1) (hNA : N ∈ Set.range A) :
    |‖ContinuousLinearMap.adjoint A N‖ - 1| ≤ ‖A - A₀‖ := by
  obtain ⟨u, hu⟩ := hNA
  have hu₀ : 0 < ‖u‖ := by
    refine norm_pos_iff.mpr ?_
    intro h
    simp [h, ← hu] at hN
  have hu₁ : ‖u‖ ≤ 1 + ‖A - A₀‖ * ‖u‖ := by
    calc
      ‖u‖ = ‖A₀ u‖ := (hA₀ u).symm
      _ ≤ ‖A u‖ + ‖A₀ u - A u‖ := norm_le_norm_add_norm_sub' _ _
      _ = 1 + ‖(A - A₀) u‖ := by rw [sub_apply, hu, hN, norm_sub_rev]
      _ ≤ _ := add_le_add le_rfl ((A - A₀).le_opNorm u)
  have hpair : 1 ≤ ‖u‖ * ‖ContinuousLinearMap.adjoint A N‖ := by
    have h := abs_real_inner_le_norm u (ContinuousLinearMap.adjoint A N)
    rwa [ContinuousLinearMap.adjoint_inner_right, hu, real_inner_self_eq_norm_sq, hN,
      one_pow, abs_one] at h
  have hlow : 1 - ‖A - A₀‖ ≤ ‖ContinuousLinearMap.adjoint A N‖ := by
    apply le_of_mul_le_mul_left ?_ hu₀
    nlinarith only [hu₁, hpair]
  have hAnorm : ‖A‖ ≤ 1 + ‖A - A₀‖ := by
    apply ContinuousLinearMap.opNorm_le_bound A (by positivity)
    intro b
    calc
      ‖A b‖ ≤ ‖A₀ b‖ + ‖A b - A₀ b‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ (1 + ‖A - A₀‖) * ‖b‖ := by
        rw [hA₀, ← sub_apply, add_mul, one_mul]
        exact add_le_add le_rfl ((A - A₀).le_opNorm b)
  have hupp : ‖ContinuousLinearMap.adjoint A N‖ ≤ 1 + ‖A - A₀‖ := by
    have h := (ContinuousLinearMap.adjoint A).le_opNorm N
    rw [hN, mul_one, LinearIsometryEquiv.norm_map] at h
    exact h.trans hAnorm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform flattening of the differential gives uniform convergence of
the conormal lengths with no continuity assumption on the normals. -/
theorem tendstoUniformlyOn_conormal_norm {F Z : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F] {K : Set Z}
    {A : ℕ → Z → E →L[ℝ] F} {A₀ : ℕ → E →L[ℝ] F} {N : ℕ → Z → F}
    (hA₀ : ∀ i (u : E), ‖A₀ i u‖ = ‖u‖)
    (hN : ∀ i z, z ∈ K → ‖N i z‖ = 1 ∧ N i z ∈ Set.range (A i z))
    (hA : ∀ ε > 0, ∀ᶠ i in atTop, ∀ z ∈ K, ‖A i z - A₀ i‖ < ε) :
    TendstoUniformlyOn (fun i z => ‖ContinuousLinearMap.adjoint (A i z) (N i z)‖)
      (fun _ => 1) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hA ε hε] with i hi z hz
  rw [dist_comm, Real.dist_eq]
  exact (abs_norm_adjoint_normal_sub_one_le _ _ (hA₀ i) _ (hN i z hz).1
    (hN i z hz).2).trans_lt (hi z hz)

end YauGap.Limit
