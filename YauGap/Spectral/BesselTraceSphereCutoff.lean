module

public import YauGap.Spectral.BesselTraceAngular
public import YauGap.Spectral.NormalChainSphereTest

@[expose] public section

open Filter Function Set
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A genuine smooth ambient test whose restriction is the spherical
cutoff times the radial gradient. -/
noncomputable def besselTraceSphereCutoff (x : E) (b : ℝ → ℝ) (y : E) : E :=
  normalChainRadialCutoff b (normalChainAngularRadius x y) • normalChainRadialVector x y

theorem bessel_trace_sphere_cutoff_smooth (x : E) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : tsupport b ⊆ Ioo 0 (Real.pi / 2)) :
    ContDiff ℝ ∞ (besselTraceSphereCutoff x b) := by
  obtain ⟨hCut, h0, hπ⟩ := normal_chain_radial_cutoff_smooth hb hs
  exact normal_chain_spherical_radial_test_smooth x _ hCut h0 hπ

theorem bessel_trace_sphere_cutoff_tangent (x y : E) (hy : ‖y‖ = 1) (b : ℝ → ℝ) :
    ⟪besselTraceSphereCutoff x b y, y⟫_ℝ = 0 := by
  rw [besselTraceSphereCutoff, real_inner_smul_left, normal_chain_radial_vector_tangent x y hy, mul_zero]

/-- The expression for the directional part of the radial test remains
valid at both poles. The smooth scalar test vanishes there even in the
presence of mass at the center. -/
theorem bessel_trace_sphere_cutoff_fderiv_pair (x y v w : E)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hv : ⟪y, v⟫_ℝ = 0) (hw : ⟪y, w⟫_ℝ = 0)
    {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hs : tsupport b ⊆ Ioo 0 (Real.pi / 2)) :
    let r := normalChainAngularRadius x y
    ⟪fderiv ℝ (besselTraceSphereCutoff x b) y v, w⟫_ℝ =
      normalChainRadialCutoff b r * Real.cos r * ⟪v, w⟫_ℝ -
        (Real.sin r * b r) * ⟪normalChainRadialUnit x y, v⟫_ℝ * ⟪normalChainRadialUnit x y, w⟫_ℝ := by
  let r := normalChainAngularRadius x y
  let φ := normalChainRadialCutoff b
  have hY : DifferentiableAt ℝ (besselTraceSphereCutoff x b) y :=
    (bessel_trace_sphere_cutoff_smooth x hb hs).differentiable (by simp) y
  have hIn : ⟪x, y⟫_ℝ ∈ Icc (-1) 1 := by
    have h := abs_real_inner_le_norm x y
    rw [hx, hy, mul_one] at h
    exact abs_le.mp h
  obtain ⟨hCut, h0, hπ⟩ := normal_chain_radial_cutoff_smooth hb hs
  change ⟪fderiv ℝ (besselTraceSphereCutoff x b) y v, w⟫_ℝ =
    φ r * Real.cos r * ⟪v, w⟫_ℝ -
      (Real.sin r * b r) * ⟪normalChainRadialUnit x y, v⟫_ℝ * ⟪normalChainRadialUnit x y, w⟫_ℝ
  by_cases hOpen : ⟪x, y⟫_ℝ ∈ Ioo (-1) 1
  · have hd := normal_chain_radial_cutoff_derivative hb.continuous ((subset_tsupport b).trans hs) r
    have h := normal_chain_spherical_radial_fderiv_pair x y v w φ (-b r) hOpen hv hw hd hY
    change ⟪fderiv ℝ (besselTraceSphereCutoff x b) y v, w⟫_ℝ =
      φ r * Real.cos r * ⟪v, w⟫_ℝ +
        (-b r * Real.sin r) * ⟪normalChainRadialUnit x y, v⟫_ℝ *
          ⟪normalChainRadialUnit x y, w⟫_ℝ at h
    rw [show -b r * Real.sin r = -(Real.sin r * b r) by ring] at h
    simpa only [neg_mul, sub_eq_add_neg] using h
  · have hPole : r = 0 ∨ r = Real.pi := by
      by_cases hL : ⟪x, y⟫_ℝ = -1
      · right
        change normalChainAngularRadius x y = Real.pi
        rw [normalChainAngularRadius, hL, Real.arccos_neg_one]
      · have hR : ⟪x, y⟫_ℝ = 1 := le_antisymm hIn.2 <| le_of_not_gt (fun h =>
          hOpen ⟨lt_of_le_of_ne hIn.1 (Ne.symm hL), h⟩)
        left
        change normalChainAngularRadius x y = 0
        rw [normalChainAngularRadius, hR, Real.arccos_one]
    have hConst : φ =ᶠ[𝓝 r] fun _ => φ r := by rcases hPole with hr | hr <;> rw [hr] <;> assumption
    have hb0 : b r = 0 := by
      apply notMem_support.mp
      intro hr
      have hr' := hs (subset_tsupport b hr)
      rcases hPole with h | h
      · exact hr'.1.ne' h
      · exact (not_lt_of_ge (half_le_self Real.pi_pos.le)) (h ▸ hr'.2)
    let γ (t : ℝ) := y + t • v
    have hγ : HasDerivAt γ v 0 := by
      simpa only [γ, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have hEq : γ 0 = y := by simp [γ]
    have hLine := normal_chain_spherical_radial_test_derivative_of_locally_constant x γ v w 0 φ hγ
      (hEq.symm ▸ hIn) (hEq.symm ▸ hw) (hEq.symm ▸ hConst)
    have hPair := HasDerivAt.inner ℝ ((hEq.symm ▸ hY.hasFDerivAt).comp_hasDerivAt 0 hγ)
      (hasDerivAt_const 0 w)
    have heq := hPair.unique hLine
    simpa only [hEq, hb0, mul_zero, zero_mul, sub_zero, inner_zero_right, zero_add, r] using heq

end YauGap.Spectral
