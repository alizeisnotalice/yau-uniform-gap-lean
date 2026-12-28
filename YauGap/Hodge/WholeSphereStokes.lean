module

public import YauGap.Geometry.ReillyClosedSphereStokes

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

private def unitRadiusBump : ContDiffBump (1 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private theorem unitRadiusBump_eventually_zero :
    (unitRadiusBump : ℝ → ℝ) =ᶠ[𝓝 0] 0 := by
  apply notMem_tsupport_iff_eventuallyEq.mp
  rw [unitRadiusBump.tsupport_eq]
  norm_num [unitRadiusBump, mem_closedBall, Real.dist_eq]

/-- A field smooth away from the origin has the usual closed-sphere Stokes identity.
A radial cutoff removes the origin without changing any germ on the unit sphere. -/
theorem integral_sphereDivergence_eq_zero_of_punctured
    {W : LocalAmbient n → LocalAmbient n}
    (hW : ∀ q ≠ 0, ContDiffAt ℝ ∞ W q)
    (hTan : ∀ q, ‖q‖ = 1 → ⟪q, W q⟫_ℝ = 0) :
    (∫ q in sphere 0 1, sphereDivergence W q ∂μHE[n + 1]) = 0 := by
  let R := fun q : LocalAmbient n => ⟪q, q⟫_ℝ
  have hR : ContDiff ℝ ∞ R := contDiff_id.inner ℝ contDiff_id
  let g := unitRadiusBump ∘ R
  have hg : ContDiff ℝ ∞ g := unitRadiusBump.contDiff.comp hR
  let Z := fun q => g q • W q
  have hZ : ContDiff ℝ ∞ Z := by
    apply contDiff_iff_contDiffAt.mpr
    intro q
    by_cases hq : q = 0
    · subst q
      have h0 : R (0 : LocalAmbient n) = 0 := inner_zero_left _ 
      have hNear := (hR.continuous.continuousAt (x := (0 : LocalAmbient n))).tendsto.eventually
        (show unitRadiusBump =ᶠ[𝓝 (R (0 : LocalAmbient n))] 0 by
          rw [h0]; exact unitRadiusBump_eventually_zero)
      apply (contDiffAt_const (c := (0 : LocalAmbient n))).congr_of_eventuallyEq
      filter_upwards [hNear] with y hy
      change g y • W y = 0
      change g y = 0 at hy
      rw [hy, zero_smul]
    · exact hg.contDiffAt.smul (hW q hq)
  have hZT q (hq : ‖q‖ = 1) : ⟪q, Z q⟫_ℝ = 0 := by
    simp [Z, real_inner_smul_right, hTan q hq]
  rw [← integral_sphereDivergence_eq_zero hZ hZT]
  apply setIntegral_congr_fun isClosed_sphere.measurableSet
  intro q hq
  have hN : ‖q‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hq
  have hRq : R q = 1 := by simp [R, real_inner_self_eq_norm_sq, hN]
  have hgEq : g =ᶠ[𝓝 q] 1 := by
    have hG : (unitRadiusBump : ℝ → ℝ) =ᶠ[𝓝 (R q)] 1 := by
      rw [hRq]
      exact unitRadiusBump.eventuallyEq_one
    exact hR.continuous.continuousAt.tendsto.eventually hG
  have hEq : Z =ᶠ[𝓝 q] W := by
    filter_upwards [hgEq] with y hy
    change g y • W y = W y
    rw [show g y = 1 from hy, one_smul]
  simp only [sphereDivergence, hEq.fderiv_eq (𝕜 := ℝ)]

end

end YauGap.Hodge
