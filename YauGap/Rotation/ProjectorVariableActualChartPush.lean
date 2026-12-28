module

public import YauGap.Rotation.ProjectorVariableActualChartPull

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Sampling

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "T" x => (ℝ ∙ x)ᗮ

def projectorVariableChartPushCut (x:V) : ContDiffBump x:=⟨1/4,3/8,by norm_num,by norm_num⟩

def projectorVariableChartPush (x:V) (Z:↥((ℝ ∙ x)ᗮ) → ℝ) (q:V):ℝ:=
  projectorVariableChartPushCut x q * Z ((T x).orthogonalProjectionOnto q)

theorem projectorVariable_chartPush_smooth {x:V} {Z:↥((ℝ ∙ x)ᗮ) → ℝ} (hZ:ContDiff ℝ ∞ Z):
    ContDiff ℝ ∞ (projectorVariableChartPush x Z):=
  (projectorVariableChartPushCut x).contDiff.mul
    (hZ.comp (T x).orthogonalProjectionOnto.contDiff)

/-- Push back actual small, smoothed tangent-plane functions to the physical
sphere. The ambient cutoff never changes the chart value or derivative on the
support, and the opposite hemisphere is excluded. -/
theorem projectorVariable_chartPush_value_deriv {x:V} (hx:‖x‖=1) {Z:↥((ℝ ∙ x)ᗮ) → ℝ}
    (hZ:ContDiff ℝ ∞ Z) {R:ℝ} (hR:0<R) (hR1:R≤1/16)
    (hSupp:tsupport Z⊆closedBall 0 R) :
    (∀u∈ball (0:T x) (1/2),projectorVariableChartPush x Z (sphereVolumeChart x u)=Z u ∧
      ‖fderiv ℝ (projectorVariableChartPush x Z) (sphereVolumeChart x u)‖≤‖fderiv ℝ Z u‖) ∧
    (∀q∈unitSphere n,q∉closedBall x (2*R) →
      projectorVariableChartPush x Z q=0 ∧ fderiv ℝ (projectorVariableChartPush x Z) q=0) := by
  let B:=projectorVariableChartPushCut x
  let P:V →L[ℝ] ↥((ℝ ∙ x)ᗮ) := (T x).orthogonalProjectionOnto
  let C:=sphereVolumeChart x
  let F:=projectorVariableChartPush x Z
  have hF: F=fun q=>B q*Z (P q):=rfl
  have hProj (u:T x):P (C u)=u:=sphereVolumeChart_projection x u
  have hDist (u:T x) (hu:u∈ball 0 (1/2)): dist (C u) x≤2*‖u‖:=by
    have hh:=(lipschitzOnWith_sphereVolumeChart x hx).dist_le_mul u hu 0 (mem_ball_self (by norm_num))
    rw [sphereVolumeChart_zero,dist_zero_right] at hh
    exact hh
  have hZ0 (q:V) (hOff:P q∉closedBall 0 R):F=ᶠ[𝓝 q] 0:=by
    have hNear:∀ᶠ y in 𝓝 q,P y∈(closedBall 0 R)ᶜ:=
      P.continuous.continuousAt.preimage_mem_nhds (isClosed_closedBall.isOpen_compl.mem_nhds hOff)
    filter_upwards [hNear] with y hy
    have hz:Z (P y)=0:=image_eq_zero_of_notMem_tsupport fun h=>hy (hSupp h)
    change B y*Z (P y)=0; rw [hz,mul_zero]
  have hB0 (q:V) (hOff:3/8<dist q x):F=ᶠ[𝓝 q] 0:=by
    have hO:IsOpen {y:V|3/8<dist y x}:=isOpen_lt continuous_const (continuous_id.dist continuous_const)
    filter_upwards [hO.mem_nhds hOff] with y hy
    have hz:B y=0:=B.zero_of_le_dist (by change 3/8≤dist y x; exact hy.le)
    change B y*Z (P y)=0; rw [hz,zero_mul]
  constructor
  · intro u hu
    by_cases h:u∈closedBall 0 R
    · have hd:dist (C u) x<1/4:=by
        have hu':‖u‖≤R:=by simpa only [mem_closedBall,dist_zero_right] using h
        linarith only [hDist u hu,hu',hR1]
      have hNear:∀ᶠ y in 𝓝 (C u),y∈ball x (1/4):=isOpen_ball.mem_nhds hd
      have hEq:F=ᶠ[𝓝 (C u)] Z∘P:=by
        filter_upwards [hNear] with y hy
        have hBy:B y=1:=B.one_of_mem_closedBall (show y∈closedBall x (1/4) from ball_subset_closedBall hy)
        change B y*Z (P y)=Z (P y);rw [hBy,one_mul]
      constructor
      · exact hEq.self_of_nhds.trans (congrArg Z (hProj u))
      · rw [hEq.fderiv_eq,((hZ.differentiable (by simp) (P (C u))).hasFDerivAt.comp (C u) P.hasFDerivAt).fderiv,hProj]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
          simpa using mul_le_mul_of_nonneg_left (T x).orthogonalProjectionOnto_norm_le (norm_nonneg (fderiv ℝ Z u)))
    · have hN:=hZ0 (C u) (by rwa [hProj])
      constructor
      · change F (C u)=Z u
        rw [hN.self_of_nhds,Pi.zero_apply,image_eq_zero_of_notMem_tsupport (fun hh=>h (hSupp hh))]
      · change ‖fderiv ℝ F (C u)‖≤‖fderiv ℝ Z u‖
        rw [hN.fderiv_eq,fderiv_zero,Pi.zero_apply,ContinuousLinearMap.opNorm_zero]
        exact norm_nonneg (fderiv ℝ Z u)
  · intro q hq hOff
    have hN:F=ᶠ[𝓝 q] 0:=by
      by_cases h:dist q x≤3/8
      · have hqp:q∈sphere (0:V) 1∩ball x (1/2):=⟨mem_sphere.mpr (by rw [dist_zero_right];exact hq),
          mem_ball.mpr (by linarith)⟩
        obtain ⟨u,hu,rfl⟩:=(sphereVolumeChart_ball_sandwich x hx (by norm_num : (0:ℝ)<1/2) le_rfl).2 hqp
        apply hZ0
        rw [hProj]
        intro hm
        have hu':‖u‖≤R:=by simpa only [mem_closedBall,dist_zero_right] using hm
        exact hOff (mem_closedBall.mpr ((hDist u hu).trans (by linarith)))
      · exact hB0 q (lt_of_not_ge h)
    exact ⟨hN.self_of_nhds,hN.fderiv_eq.trans (congrFun fderiv_zero q)⟩

end YauGap.Rotation
