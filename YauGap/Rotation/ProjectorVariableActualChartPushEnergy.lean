module

public import YauGap.Rotation.ProjectorVariableActualChartPush
public import YauGap.Rotation.ProjectorVariableActualChartUpper

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Sampling

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "T" x => (ℝ ∙ x)ᗮ

/-- The sphere pushforward preserves actual small chart energy up to the
true graph distortion, for both values and the ambient first derivative.
Consequently this also controls the intrinsic derivative. -/
theorem projectorVariable_chartPush_energy {x:V} (hx:‖x‖=1) {Z:↥((ℝ ∙ x)ᗮ) → ℝ}
    (hZ:ContDiff ℝ ∞ Z) {R:ℝ} (hR:0<R) (hR1:R≤1/16) (hSupp:tsupport Z⊆closedBall 0 R):
    (∫⁻ q,ENNReal.ofReal (‖projectorVariableChartPush x Z q‖^2)∂sphereVolume n)≤
      (2:ℝ≥0∞)^(n+1)*(∫⁻ u,ENNReal.ofReal (‖Z u‖^2)) ∧
    (∫⁻ q,ENNReal.ofReal (‖fderiv ℝ (projectorVariableChartPush x Z) q‖^2)∂sphereVolume n)≤
      (2:ℝ≥0∞)^(n+1)*(∫⁻ u,ENNReal.ofReal (‖fderiv ℝ Z u‖^2)) := by
  let C:=sphereVolumeChart x
  let A:=ball (0:T x) (1/2)
  let F:=projectorVariableChartPush x Z
  let m:Measure V:=μHE[n+1]
  obtain ⟨hInside,hOutside⟩:=projectorVariable_chartPush_value_deriv hx hZ hR hR1 hSupp
  have hS:C '' A⊆unitSphere n:=by
    rintro q ⟨u,hu,rfl⟩
    exact norm_sphereVolumeChart_eq_one x hx u (by have h:=mem_ball.mp hu;rw [dist_zero_right] at h;linarith)
  have hSup:unitSphere n∩closedBall x (2*R)⊆C '' A:=by
    intro q hq
    apply (sphereVolumeChart_ball_sandwich x hx (by norm_num : (0:ℝ)<1/2) le_rfl).2
    exact ⟨mem_sphere.mpr (by rw [dist_zero_right];exact hq.1),
      mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hq.2) (by linarith))⟩
  have hA:MeasurableSet (C '' A):=(measurableEmbedding_sphereVolumeChart x).measurableSet_image' isOpen_ball.measurableSet
  have hd:Module.finrank ℝ (T x)=n+1:=by
    have hx0:x≠0:=by intro h; simp [h] at hx
    have : Fact (Module.finrank ℝ V=n+1+1):=⟨by simp⟩
    exact Submodule.finrank_orthogonal_span_singleton hx0
  have hTransfer (g:V → ℝ≥0∞) (h0:∀q∈unitSphere n,q∉C '' A →g q=0) (v:↥((ℝ ∙ x)ᗮ) →ℝ≥0∞)
      (h1:∀u∈A,g (C u)≤v u):
      (∫⁻ q,g q∂sphereVolume n)≤(2:ℝ≥0∞)^(n+1)*(∫⁻ u,v u) := by
    have hEq:(∫⁻ q,g q∂sphereVolume n)=∫⁻ q in C '' A,g q∂m:=by
      change (∫⁻ q,g q∂m.restrict (unitSphere n))=_
      rw [←lintegral_indicator hA]
      -- Compare the two pointwise supported integrands in the ambient measure.
      rw [←lintegral_indicator (isCompact_unitSphere n).measurableSet]
      apply lintegral_congr
      intro q
      by_cases hq:q∈C '' A
      · rw [indicator_of_mem hq,indicator_of_mem (hS hq)]
      · rw [indicator_of_notMem hq]
        by_cases hs:q∈unitSphere n
        · rw [indicator_of_mem hs,h0 q hs hq]
        · rw [indicator_of_notMem hs]
    rw [hEq]
    exact projectorVariable_sphereChart_volume_upper x hx (n+1) hd isOpen_ball.measurableSet Subset.rfl g v h1
  constructor
  · apply hTransfer (fun q=>ENNReal.ofReal (‖F q‖^2)) (v:=fun u=>ENNReal.ofReal (‖Z u‖^2))
    · intro u hu
      change ENNReal.ofReal (‖F (C u)‖^2)≤ENNReal.ofReal (‖Z u‖^2)
      rw [show F (C u)=Z u from (hInside u hu).1]
    · intro q hq ho
      change ENNReal.ofReal (‖F q‖^2)=0
      rw [show F q=0 from (hOutside q hq (fun h=>ho (hSup ⟨hq,h⟩))).1];simp
  · apply hTransfer (fun q=>ENNReal.ofReal (‖fderiv ℝ F q‖^2)) (v:=fun u=>ENNReal.ofReal (‖fderiv ℝ Z u‖^2))
    · intro u hu
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg (fderiv ℝ F (C u))) (hInside u hu).2 2)
    · intro q hq ho
      change ENNReal.ofReal (‖fderiv ℝ F q‖^2)=0
      rw [show fderiv ℝ F q=0 from (hOutside q hq (fun h=>ho (hSup ⟨hq,h⟩))).2]
      simp only [ContinuousLinearMap.opNorm_zero,zero_pow (by decide : (2:ℕ)≠0),ENNReal.ofReal_zero]

end YauGap.Rotation
