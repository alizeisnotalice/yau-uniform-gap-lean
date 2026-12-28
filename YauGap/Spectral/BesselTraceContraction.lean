module

public import YauGap.Spectral.BesselTraceSphereCutoff

@[expose] public section

open Filter Function Set
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem bessel_trace_radial_unit_tangent (x y : E) (hy : ‖y‖ = 1) :
    ⟪normalChainRadialUnit x y, y⟫_ℝ = 0 := by
  rw [normalChainRadialUnit, real_inner_smul_left, normal_chain_radial_vector_tangent x y hy, mul_zero]

/-- The totalized radial unit vector is a unit vector off the poles and
has length zero at either pole. -/
theorem bessel_trace_radial_unit_norm_le (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖normalChainRadialUnit x y‖ ≤ 1 := by
  let r := normalChainAngularRadius x y
  have hr₀ : 0 ≤ r := Real.arccos_nonneg _
  have hrπ : r ≤ Real.pi := Real.arccos_le_pi _
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hr₀ hrπ
  rw [normalChainRadialUnit, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs),
    normal_chain_radial_vector_norm x y hx hy]
  by_cases h : Real.sin r = 0
  · simp [r] at h
    rw [h, mul_zero]
    exact zero_le_one
  · exact (inv_mul_cancel₀ h).le

/-- Compute the trace of the derivative of the smooth radial test against
a tangent tensor represented by a genuine linear operator. The
ambient basis is projected onto the round tangent space before taking
the first derivative. -/
theorem bessel_trace_sphere_cutoff_trace {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) (x y : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (C : E →L[ℝ] E) (hTan : ∀ v, ⟪y, C v⟫_ℝ = 0) (q : ℝ)
    (hTrace : (∑ j, ⟪e j, C (e j)⟫_ℝ) = q)
    {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hs : tsupport b ⊆ Ioo 0 (Real.pi / 2)) :
    let r := normalChainAngularRadius x y
    let u := normalChainRadialUnit x y
    (∑ j, ⟪fderiv ℝ (besselTraceSphereCutoff x b) y (Geometry.roundProjection y (e j)), C (e j)⟫_ℝ) =
      q * (Real.cos r * normalChainRadialCutoff b r) - (Real.sin r * b r) * ⟪u, C u⟫_ℝ := by
  let r := normalChainAngularRadius x y
  let u := normalChainRadialUnit x y
  let P := Geometry.roundProjection y
  have hUt : ⟪u, y⟫_ℝ = 0 := bessel_trace_radial_unit_tangent x y hy
  have hMetric (j : ι) : ⟪P (e j), C (e j)⟫_ℝ = ⟪e j, C (e j)⟫_ℝ := by
    simp only [P, Geometry.roundProjection, inner_sub_left, real_inner_smul_left, hTan,
      mul_zero, sub_zero]
  have hInner (j : ι) : ⟪u, P (e j)⟫_ℝ = ⟪e j, u⟫_ℝ := by
    simp only [P, Geometry.roundProjection, inner_sub_right, real_inner_smul_right, hUt,
      mul_zero, sub_zero, real_inner_comm u (e j)]
  have hRank : (∑ j, ⟪e j, u⟫_ℝ * ⟪u, C (e j)⟫_ℝ) = ⟪u, C u⟫_ℝ := by
    have h := congrArg (fun w => ⟪u, C w⟫_ℝ) (e.sum_repr' u)
    simpa only [map_sum, map_smul, inner_sum, real_inner_smul_right] using h
  have hTerm (j : ι) :
      ⟪fderiv ℝ (besselTraceSphereCutoff x b) y (P (e j)), C (e j)⟫_ℝ =
        (Real.cos r * normalChainRadialCutoff b r) * ⟪e j, C (e j)⟫_ℝ -
          (Real.sin r * b r) * (⟪e j, u⟫_ℝ * ⟪u, C (e j)⟫_ℝ) := by
    have h := bessel_trace_sphere_cutoff_fderiv_pair x y (P (e j)) (C (e j)) hx hy
      (Geometry.inner_roundProjection_eq_zero hy _) (hTan _) hb hs
    change ⟪fderiv ℝ (besselTraceSphereCutoff x b) y (P (e j)), C (e j)⟫_ℝ =
      normalChainRadialCutoff b r * Real.cos r * ⟪P (e j), C (e j)⟫_ℝ -
        (Real.sin r * b r) * ⟪u, P (e j)⟫_ℝ * ⟪u, C (e j)⟫_ℝ at h
    rw [h, hMetric, hInner]
    ring
  change (∑ j, ⟪fderiv ℝ (besselTraceSphereCutoff x b) y (P (e j)), C (e j)⟫_ℝ) = _
  simp_rw [hTerm, Finset.sum_sub_distrib, ← Finset.mul_sum, hTrace, hRank]
  ring

end YauGap.Spectral
