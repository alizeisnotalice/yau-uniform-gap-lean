module
public import YauGap.Limit.ActualCompactLipPhysicalAngular
public import YauGap.Hodge.ActualProductTestLipTracePhysical
public import YauGap.Rotation.IncrementScalarBochner

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling
namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "vol" => sphereVolume n

/-- Smooth tests in the actual weak Green formula for the true
coefficient; both limiting fields are genuinely represented. -/
theorem actualCompact_weak_green {u φ:V→ℝ}(P:ActualProductWeakCoefficientData M u)
    (hφ:ContDiff ℝ ∞ φ):
    (∫x,⟪gradient (radialExtension u) x,roundGradient φ x⟫_ℝ∂vol)=
      ∫x,u x*(-roundLaplacian φ x)∂vol:=by
  letI:IsFiniteMeasure vol:=finite_sphereVolume n
  have hS:∀ᵐ x∂vol,x∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hC:Continuous (roundGradient φ):=continuous_iff_continuousAt.mpr
    (fun _=>(contDiffAt_sphereProjectedGradient_of_contDiffAt hφ.contDiffAt).continuousAt)
  obtain ⟨A,hA⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hC.continuousOn
  obtain ⟨D,hD⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn
    (continuous_roundLaplacian hφ).neg.continuousOn
  let A₀:=max A 0
  let D₀:=max D 0
  have hL:Tendsto (fun j=>∫x,⟪gradient (radialExtension (P.u j)) x,roundGradient φ x⟫_ℝ∂vol)
      atTop (𝓝 (∫x,⟪gradient (radialExtension u) x,roundGradient φ x⟫_ℝ∂vol)):=by
    apply tendsto_integral_of_dominated_convergence (fun x=>‖P.G x‖*A₀)
    · intro j
      have hR:Continuous (roundGradient (P.u j)):=continuous_iff_continuousAt.mpr
        (fun _=>(contDiffAt_sphereProjectedGradient_of_contDiffAt (P.smooth j).contDiffAt).continuousAt)
      refine (hR.inner hC).aestronglyMeasurable.congr ?_
      filter_upwards [hS] with x hx
      rw [gradient_radialExtension_eq_sphereProjectedGradient hx ((P.smooth j).differentiable (by simp) _)]
      rfl
    · exact (P.G_memLp.integrable (by norm_num)).norm.mul_const _
    · intro j
      filter_upwards [hS,P.radial_bound j] with x hx hq
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (hq.trans (le_abs_self _)) ((hA x hx).trans (le_max_left _ _))
          (norm_nonneg _) (norm_nonneg _))
    · filter_upwards [P.radial_limit] with x hx
      exact hx.inner tendsto_const_nhds
  have hR:Tendsto (fun j=>∫x,P.u j x*(-roundLaplacian φ x)∂vol) atTop
      (𝓝 (∫x,u x*(-roundLaplacian φ x)∂vol)):=by
    apply tendsto_integral_of_dominated_convergence (fun _=>P.B*D₀)
    · intro j
      exact ((P.smooth j).continuous.mul (continuous_roundLaplacian hφ).neg).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      filter_upwards [hS] with x hx
      rw [norm_mul]
      exact mul_le_mul (P.value_bound j x hx) ((hD x hx).trans (le_max_left _ _)) (norm_nonneg _) P.nonneg
    · filter_upwards [hS] with x hx
      exact (P.value_limit x hx).mul tendsto_const_nhds
  have he(j:ℕ):(∫x,⟪gradient (radialExtension (P.u j)) x,roundGradient φ x⟫_ℝ∂vol)=
      ∫x,P.u j x*(-roundLaplacian φ x)∂vol:=by
    rw [increment_round_green hφ (P.smooth j)]
    apply integral_congr_ae
    filter_upwards [hS] with x hx
    rw [gradient_radialExtension_eq_sphereProjectedGradient hx ((P.smooth j).differentiable (by simp) _)]
    rfl
  exact tendsto_nhds_unique (hL.congr he) hR

/-- Approximation of a Lipschitz test in the true weak radial-gradient
pairing against a fixed compact potential. -/
theorem actualCompact_test_gradient_limit {u ψ:V→ℝ}
    (P:ActualProductWeakCoefficientData M u)(Q:ActualProductScalarData M ψ):
    Tendsto (fun j=>∫x,⟪gradient (radialExtension u) x,roundGradient (Q.u j) x⟫_ℝ∂vol) atTop
      (𝓝 (∫x,⟪gradient (radialExtension u) x,gradient (radialExtension ψ) x⟫_ℝ∂vol)):=by
  letI:IsFiniteMeasure vol:=finite_sphereVolume n
  have hS:∀ᵐ x∂vol,x∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hU:=actualProduct_weak_radial_memLp P
  apply tendsto_integral_of_dominated_convergence (fun x=>‖gradient (radialExtension u) x‖*Q.B)
  · intro j
    have hR:Continuous (roundGradient (Q.u j)):=continuous_iff_continuousAt.mpr
      (fun _=>(contDiffAt_sphereProjectedGradient_of_contDiffAt (Q.smooth j).contDiffAt).continuousAt)
    exact hU.aestronglyMeasurable.inner hR.aestronglyMeasurable
  · exact (hU.integrable (by norm_num)).norm.mul_const _
  · intro j
    filter_upwards [hS] with x hx
    have h:=Q.radial_bound j x hx
    rw [gradient_radialExtension_eq_sphereProjectedGradient hx ((Q.smooth j).differentiable (by simp) _)] at h
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  · filter_upwards [hS,Q.radial_limit] with x hx hL
    have he(j:ℕ):roundGradient (Q.u j) x=gradient (radialExtension (Q.u j)) x:=by
      rw [gradient_radialExtension_eq_sphereProjectedGradient hx ((Q.smooth j).differentiable (by simp) _)]
      rfl
    simp_rw [he]
    exact tendsto_const_nhds.inner hL

end YauGap.Limit
