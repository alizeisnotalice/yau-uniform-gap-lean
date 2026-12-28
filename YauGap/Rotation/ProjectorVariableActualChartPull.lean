module

public import YauGap.Rotation.ProjectorVariableActualSmoothing
public import YauGap.Rotation.ProjectorSphereChartTransfer
public import YauGap.Sampling.VolumeSphereSmooth
public import YauGap.Hodge.CoordinateTrace

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Sampling

namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "T" x => (ℝ ∙ x)ᗮ

def projectorVariableChartCut (x:V) : ContDiffBump (0:T x):=⟨1/4,3/8,by norm_num,by norm_num⟩

/-- The tangible scalar coordinate pullback of the actual spherical tangent
test. A fixed compact cutoff extends it to the whole tangent plane. -/
def projectorVariableChartPull (x:V) (Y:V → V) (a:Fin (n+2)) (u:T x):ℝ :=
  projectorVariableChartCut x u * tangentComponent Y a (sphereVolumeSmoothChart x u)

theorem projectorVariable_chartPull_smooth {x:V} {Y:V → V} (hY:ContDiff ℝ ∞ Y) (a:Fin (n+2)):
    ContDiff ℝ ∞ (projectorVariableChartPull x Y a):=
  (projectorVariableChartCut x).contDiff.mul ((contDiff_tangentComponent hY a).comp (contDiff_sphereVolumeSmoothChart x))

/-- Exact chart value and support transfer for a genuine test in a small
spherical patch, not an arbitrary Euclidean test. -/
theorem projectorVariable_chartPull_value_support {x:V} (hx:‖x‖=1) {Y:V → V}
    {R:ℝ} (hR:0<R) (hR1:R≤1/8)
    (hSupport:∀q∈unitSphere n,q∉ball x R → radialTangentField Y q=0) (a:Fin (n+2)):
    (∀u∈ball (0:T x) (1/2),projectorVariableChartPull x Y a u=tangentComponent Y a (sphereVolumeChart x u))∧
    tsupport (projectorVariableChartPull x Y a)⊆closedBall (0:T x) R := by
  let B:=projectorVariableChartCut x
  have hZero (u:T x) (hu:‖u‖<1/2) (hR':R≤‖u‖):tangentComponent Y a (sphereVolumeChart x u)=0:=by
    have hq1:=norm_sphereVolumeChart_eq_one x hx u (by linarith)
    have hdist:‖u‖≤dist (sphereVolumeChart x u) x:=by
      simpa only [dist_zero_right,sphereVolumeChart_zero] using sphereVolumeChart_dist_ge x u 0
    have hOff:sphereVolumeChart x u∉ball x R:=not_lt.mpr (hR'.trans hdist)
    rw [tangentComponent_eq Y a hq1,hSupport _ hq1 hOff,inner_zero_right]
  have hEq (u:T x) (hu:u∈ball (0:T x) (1/2)):projectorVariableChartPull x Y a u=tangentComponent Y a (sphereVolumeChart x u):=by
    have hu':‖u‖<1/2:=by simpa only [mem_ball,dist_zero_right] using hu
    unfold projectorVariableChartPull
    rw [sphereVolumeSmoothChart_eq x u (ball_subset_closedBall hu)]
    by_cases huv:‖u‖≤1/4
    · have hB:B u=1:=B.one_of_mem_closedBall (mem_closedBall.mpr (by change dist u 0≤1/4; rwa [dist_zero_right]))
      rw [show projectorVariableChartCut x u=1 from hB,one_mul]
    · rw [hZero u hu' (hR1.trans (by linarith only [lt_of_not_ge huv])),mul_zero]
  refine ⟨hEq,?_⟩
  apply closure_minimal _ isClosed_closedBall
  intro u hu
  by_contra hOff
  have hOff':R<‖u‖:=by simpa only [mem_closedBall,dist_zero_right,not_le] using hOff
  by_cases hu':‖u‖<1/2
  · exact (mem_support.mp hu) ((hEq u (mem_ball.mpr (by rwa [dist_zero_right]))).trans (hZero u hu' hOff'.le))
  · have hz:B u=0:=B.zero_of_le_dist (by change 3/8≤dist u 0; rw [dist_zero_right];linarith only [le_of_not_gt hu'])
    exact (mem_support.mp hu) (by simp only [projectorVariableChartPull,show projectorVariableChartCut x u=0 from hz,zero_mul])

/-- Actual chart energy pullback with the physical covariant first derivative
budget; all integrals use the genuine spherical volume. -/
theorem projectorVariable_chartPull_energy {x:V} (hx:‖x‖=1) {Y:V → V} (hY:ContDiff ℝ ∞ Y)
    {R:ℝ} (hR:0<R) (hR1:R≤1/8)
    (hSupport:∀q∈unitSphere n,q∉ball x R → radialTangentField Y q=0) (a:Fin (n+2)):
    (∫⁻ u,ENNReal.ofReal (‖projectorVariableChartPull x Y a u‖^2))≤
      ∫⁻ q,ENNReal.ofReal (‖radialTangentField Y q‖^2)∂sphereVolume n ∧
    (∫⁻ u,ENNReal.ofReal (‖fderiv ℝ (projectorVariableChartPull x Y a) u‖^2))≤
      8*∫⁻ q,ENNReal.ofReal (‖oneFormJetRep Y q‖^2)∂sphereVolume n := by
  let A:=ball (0:T x) (1/2)
  let F:=projectorVariableChartPull x Y a
  let C:=sphereVolumeChart x
  obtain ⟨hEq,hSupp⟩:=projectorVariable_chartPull_value_support hx hR hR1 hSupport a
  have hA:tsupport F⊆A:=hSupp.trans (closedBall_subset_ball (by linarith))
  have hD:tsupport (fderiv ℝ F)⊆A:=(tsupport_fderiv_subset ℝ).trans hA
  have hImg:C '' A⊆unitSphere n:=by
    rintro q ⟨u,hu,rfl⟩
    exact norm_sphereVolumeChart_eq_one x hx u (by have h:=mem_ball.mp hu;rw [dist_zero_right] at h;linarith)
  have hμ:(μHE[n+1]:Measure V).restrict (C '' A)≤sphereVolume n:=Measure.restrict_mono hImg le_rfl
  have hd:Module.finrank ℝ (T x)=n+1:=by
    have hx0:x≠0:=by intro h; simp [h] at hx
    have : Fact (Module.finrank ℝ V=n+1+1):=⟨by simp⟩
    exact Submodule.finrank_orthogonal_span_singleton hx0
  have hF0 : (∫⁻ u,ENNReal.ofReal (‖F u‖^2))=∫⁻ u in A,ENNReal.ofReal (‖F u‖^2) := by
    rw [←lintegral_indicator (show MeasurableSet A from isOpen_ball.measurableSet)]
    apply lintegral_congr
    intro u
    by_cases hu:u∈A
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu,image_eq_zero_of_notMem_tsupport (fun h=>hu (hA h)),norm_zero,zero_pow (by decide : (2:ℕ)≠0),ENNReal.ofReal_zero]
  have hF1 : (∫⁻ u,ENNReal.ofReal (‖fderiv ℝ F u‖^2))=∫⁻ u in A,ENNReal.ofReal (‖fderiv ℝ F u‖^2) := by
    rw [←lintegral_indicator (show MeasurableSet A from isOpen_ball.measurableSet)]
    apply lintegral_congr
    intro u
    by_cases hu:u∈A
    · rw [indicator_of_mem hu]
    · rw [indicator_of_notMem hu,image_eq_zero_of_notMem_tsupport (fun h=>hu (hD h))]; simp only [ContinuousLinearMap.opNorm_zero,zero_pow (by decide : (2:ℕ)≠0),ENNReal.ofReal_zero]
  constructor
  · rw [show (projectorVariableChartPull x Y a)=F from rfl,hF0]
    calc
      _≤∫⁻ u in A,ENNReal.ofReal (‖radialTangentField Y (C u)‖^2):=by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with u hu
        rw [show F u=tangentComponent Y a (C u) from hEq u hu,Real.norm_eq_abs,sq_abs]
        exact ENNReal.ofReal_le_ofReal (tangentComponent_sq_le a (hImg (mem_image_of_mem _ hu)))
      _≤∫⁻ q in C '' A,ENNReal.ofReal (‖radialTangentField Y q‖^2)∂(μHE[n+1]:Measure V):=
        projector_sphereChart_volume_lower x hx (n+1) hd (U:=A) Subset.rfl (fun q=>ENNReal.ofReal (‖radialTangentField Y q‖^2))
      _≤_:=lintegral_mono' hμ le_rfl
  · rw [show projectorVariableChartPull x Y a=F from rfl,hF1]
    calc
      _≤∫⁻ u in A,8*ENNReal.ofReal (‖oneFormJetRep Y (C u)‖^2):=by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with u hu
        have hq1:‖C u‖=1:=hImg (mem_image_of_mem _ hu)
        have he:F=ᶠ[𝓝 u] tangentComponent Y a∘sphereVolumeSmoothChart x:=by
          filter_upwards [isOpen_ball.mem_nhds hu] with v hv
          rw [show F v=tangentComponent Y a (C v) from hEq v hv,Function.comp_apply,
            sphereVolumeSmoothChart_eq x v (ball_subset_closedBall hv)]
        rw [he.fderiv_eq,show (8:ℝ≥0∞)=ENNReal.ofReal 8 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
        apply ENNReal.ofReal_le_ofReal
        have h1:=norm_fderiv_sphereVolumeSmoothChart_comp_le (tangentComponent Y a)
          ((contDiff_tangentComponent hY a).of_le (by simp)) x hx u hu
        have h2:=norm_roundGradient_tangentComponent_sq_le hY a hq1
        have h2':‖sphereVolumeGradient (tangentComponent Y a) (C u)‖^2≤
            2*(covariantEnergy Y (C u)+‖radialTangentField Y (C u)‖^2):=h2
        rw [oneFormJetRep_norm_sq]
        have h3:=pow_le_pow_left₀ (norm_nonneg (fderiv ℝ (tangentComponent Y a∘sphereVolumeSmoothChart x) u)) h1 2
        change ‖fderiv ℝ (tangentComponent Y a∘sphereVolumeSmoothChart x) u‖^2 ≤ (2*‖sphereVolumeGradient (tangentComponent Y a) (C u)‖)^2 at h3
        nlinarith only [h2',h3]
      _=8*∫⁻ u in A,ENNReal.ofReal (‖oneFormJetRep Y (C u)‖^2):=by
        exact lintegral_const_mul' _ _ (by norm_num)
      _≤8*∫⁻ q in C '' A,ENNReal.ofReal (‖oneFormJetRep Y q‖^2)∂(μHE[n+1]:Measure V):=
        by gcongr; exact projector_sphereChart_volume_lower x hx (n+1) hd (U:=A) Subset.rfl (fun q=>ENNReal.ofReal (‖oneFormJetRep Y q‖^2))
      _≤_:=by gcongr

end YauGap.Rotation
