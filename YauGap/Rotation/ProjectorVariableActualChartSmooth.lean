module

public import YauGap.Rotation.ProjectorVariableActualChartPushEnergy
public import YauGap.Rotation.ProjectorVariableActualLIntegral
public import YauGap.Rotation.ProjectorVariableActualBumpConstant

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal Pointwise
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Sampling

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "T" x => (ℝ ∙ x)ᗮ

set_option maxHeartbeats 700000 in
/-- Actual chart smoothing of one true tangent coordinate on a physical
patch. The energy and discarded trace estimates are on the original sphere
and the original hypersurface measure, with no abstract smoothing premise. -/
theorem projectorVariable_chart_smoothing_full {x:V} (hx:‖x‖=1) {Y:V → V} (hY:ContDiff ℝ ∞ Y)
    {R r ε κ:ℝ} (hR:0<R) (hr:0<r) (hε:0<ε) (hε1:ε≤1) (hκ:0≤κ)
    (hSmall:R+ε*r≤1/16)
    (hSupport:∀q∈unitSphere n,q∉ball x R → radialTangentField Y q=0)
    (a:Fin (n+2)) {μ:Measure V} [IsFiniteMeasure μ] {U:Set (T x)} (hUmeas:MeasurableSet U) (hU:U⊆ball 0 (1/2))
    (hGrowth:∀q∈sphereVolumeChart x '' U,∀l,0<l → l≤6*r → μ (ball q l)≤ENNReal.ofReal (κ*l^n)) :
    ∃Z:V → ℝ,ContDiff ℝ ∞ Z ∧
      (∀q∈unitSphere n,q∉closedBall x (2*(R+ε*r)) → Z q=0 ∧ fderiv ℝ Z q=0) ∧
      (∫⁻ q,ENNReal.ofReal (‖Z q‖^2)∂sphereVolume n)≤
        (2:ℝ≥0∞)^(n+1)*(∫⁻ q,ENNReal.ofReal (‖radialTangentField Y q‖^2)∂sphereVolume n) ∧
      (∫⁻ q,ENNReal.ofReal (‖fderiv ℝ Z q‖^2)∂sphereVolume n)≤
        (2:ℝ≥0∞)^(n+1)*8*(∫⁻ q,ENNReal.ofReal (‖oneFormJetRep Y q‖^2)∂sphereVolume n) ∧
      (∫⁻ q in sphereVolumeChart x '' U,ENNReal.ofReal (‖Z q-tangentComponent Y a q‖^2)∂μ)≤
        ENNReal.ofReal (34*ε*(κ*6^n*r)/(volume (closedBall (0:T x) 1)).toReal)*8*
          (∫⁻ q,ENNReal.ofReal (‖oneFormJetRep Y q‖^2)∂sphereVolume n) ∧
      (∀q,(ε*r)^(n+1)*‖Z q‖^2≤
        ((2:ℝ)^(n+1)/(volume (closedBall (0:T x) 1)).toReal)^2 *
          (volume (closedBall (0:T x) 1)).toReal *
          ∫ u,‖projectorVariableChartPull x Y a u‖^2) ∧
      (∫⁻ q in sphereVolumeChart x '' U,ENNReal.ofReal (‖Z q‖^2)∂μ)≤
        ENNReal.ofReal (2*(κ*6^n)/((volume (closedBall (0:T x) 1)).toReal*r))*
          (∫⁻ q,ENNReal.ofReal (‖radialTangentField Y q‖^2)∂sphereVolume n) +
        ENNReal.ofReal (8*(κ*6^n)*r/(volume (closedBall (0:T x) 1)).toReal)*8*
          (∫⁻ q,ENNReal.ofReal (‖oneFormJetRep Y q‖^2)∂sphereVolume n) := by
  let F:=projectorVariableChartPull x Y a
  let C:=sphereVolumeChart x
  have hR1:R≤1/8:=by linarith only [hSmall,mul_pos hε hr]
  have hd:Module.finrank ℝ (T x)=n+1:=by
    have hx0:x≠0:=by intro h; simp [h] at hx
    have : Fact (Module.finrank ℝ V=n+1+1):=⟨by simp⟩
    exact Submodule.finrank_orthogonal_span_singleton hx0
  letI : Nontrivial (T x):=Module.finrank_pos_iff.mp (by rw [hd];omega)
  have hF:=projectorVariable_chartPull_smooth (x:=x) hY a
  obtain ⟨hFval,hFS⟩:=projectorVariable_chartPull_value_support hx hR hR1 hSupport a
  have hFC:HasCompactSupport F:=(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hFS
  let μ':Measure (T x):=(μ.comap C).restrict U
  letI : IsFiniteMeasure μ':=projector_sphereChart_active_isFinite x μ U
  have hμ':∀s,0<s → s≤r → ∀z,μ' (closedBall z s)≤ENNReal.ofReal (((κ*6^n*r)/r)*s^n):=by
    intro s hs hsr z
    rw [mul_div_cancel_right₀ _ hr.ne']
    exact projector_sphereChart_growth n x hx μ hU hGrowth s hs hsr z
  let Z:=projectorLocalConvolution ((projectorSmoothingBump (T x)).normed volume) (ε*r) F
  obtain ⟨hZ,hZS,hZ₀,hZ₁,hZE⟩:=projectorVariable_euclidean_smoothing n hd
    (μ:=μ') (σ:=κ*6^n*r) (by positivity) hr hε hε1 hμ' hF hFC
  have hZS':tsupport Z⊆closedBall (0:T x) (R+ε*r):=by
    apply hZS.trans
    rintro z ⟨u,hu,v,hv,rfl⟩
    have hu':‖u‖≤ε*r:=by simpa only [mem_closedBall,dist_zero_right] using hu
    have hv':‖v‖≤R:=by simpa only [mem_closedBall,dist_zero_right] using hFS hv
    exact mem_closedBall.mpr (by rw [dist_zero_right];exact (norm_add_le _ _).trans (by linarith))
  have hZC:HasCompactSupport Z:=(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hZS'
  have hEu0:(∫⁻ u,ENNReal.ofReal (‖Z u‖^2))≤∫⁻ u,ENNReal.ofReal (‖F u‖^2):=by
    rw [←ofReal_integral_eq_lintegral_ofReal ((hZ.continuous.memLp_of_hasCompactSupport hZC : MemLp Z 2 volume).integrable_norm_pow (by decide)) (Eventually.of_forall fun _=>sq_nonneg _),
      ←ofReal_integral_eq_lintegral_ofReal ((hF.continuous.memLp_of_hasCompactSupport hFC : MemLp F 2 volume).integrable_norm_pow (by decide)) (Eventually.of_forall fun _=>sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hZ₀
  have hEu1:(∫⁻ u,ENNReal.ofReal (‖fderiv ℝ Z u‖^2))≤∫⁻ u,ENNReal.ofReal (‖fderiv ℝ F u‖^2):=by
    have hZ2:MemLp (fderiv ℝ Z) 2 volume:=(hZ.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (HasCompactSupport.fderiv (𝕜:=ℝ) hZC)
    have hF2:MemLp (fderiv ℝ F) 2 volume:=(hF.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (HasCompactSupport.fderiv (𝕜:=ℝ) hFC)
    exact projectorVariable_lintegral_norm_sq_le (F:=fderiv ℝ F) (Z:=fderiv ℝ Z) hF2 hZ2 hZ₁
  let Z' := projectorVariableChartPush x Z
  have hRpos:0<R+ε*r:=by positivity
  obtain ⟨hInside,hOutside⟩:=projectorVariable_chartPush_value_deriv hx hZ hRpos hSmall hZS'
  obtain ⟨hP0,hP1⟩:=projectorVariable_chartPush_energy hx hZ hRpos hSmall hZS'
  obtain ⟨hY0,hY1⟩:=projectorVariable_chartPull_energy hx hY hR hR1 hSupport a
  refine ⟨Z',projectorVariable_chartPush_smooth hZ,hOutside,
    hP0.trans (mul_le_mul' le_rfl (hEu0.trans hY0)),?_,?_,?_,?_⟩
  · rw [mul_assoc]
    exact hP1.trans (mul_le_mul' le_rfl (hEu1.trans hY1))
  · have hEq:(∫⁻ q in C '' U,ENNReal.ofReal (‖Z' q-tangentComponent Y a q‖^2)∂μ)=
        ∫⁻ u,ENNReal.ofReal (‖Z u-F u‖^2)∂μ' := by
      rw [←projector_sphereChart_lintegral x μ U]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=μ.comap C) hUmeas] with u hu
      change ENNReal.ofReal (‖Z' (C u)-tangentComponent Y a (C u)‖^2)=ENNReal.ofReal (‖Z u-F u‖^2)
      rw [show Z' (C u)=Z u from (hInside u (hU hu)).1,show F u=tangentComponent Y a (C u) from hFval u (hU hu)]
    rw [hEq,mul_assoc]
    exact hZE.trans (mul_le_mul' le_rfl hY1)
  · intro q
    let b:=projectorSmoothingBump (T x)
    let v:ℝ:=(volume (closedBall (0:T x) 1)).toReal
    let K:ℝ:=(2:ℝ)^(n+1)/v
    obtain ⟨hK,hB⟩:=projectorVariable_chart_bump_constant hx
    have hF₂:MemLp F 2 volume:=hF.continuous.memLp_of_hasCompactSupport hFC
    have h:=projectorLocalConvolution_sq_le b.continuous_normed hK.le hB (mul_pos hε hr) hF₂ ((T x).orthogonalProjectionOnto q)
    rw [hd] at h
    have hFbound:(∫ u in closedBall ((T x).orthogonalProjectionOnto q) (ε*r),‖F u‖^2)≤∫ u,‖F u‖^2:=
      setIntegral_le_integral (s:=closedBall ((T x).orthogonalProjectionOnto q) (ε*r)) (hF₂.integrable_norm_pow (by decide)) (Eventually.of_forall fun _=>sq_nonneg _)
    have hZbound:‖Z' q‖≤‖Z ((T x).orthogonalProjectionOnto q)‖:=by
      change ‖projectorVariableChartPushCut x q*Z ((T x).orthogonalProjectionOnto q)‖≤_
      rw [norm_mul,Real.norm_of_nonneg (projectorVariableChartPushCut x).nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) (projectorVariableChartPushCut x).le_one
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hZbound 2) (by positivity)).trans
      (h.trans (mul_le_mul_of_nonneg_left hFbound (by positivity)))
  · have hZ₂:MemLp Z 2 volume:=hZ.continuous.memLp_of_hasCompactSupport hZC
    have hDZ₂:MemLp (fderiv ℝ Z) 2 volume:=(hZ.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (HasCompactSupport.fderiv (𝕜:=ℝ) hZC)
    have hμGrowth:∀s,0<s → s≤r → ∀z,μ' (closedBall z s)≤ENNReal.ofReal ((κ*6^n)*s^n):=
      projector_sphereChart_growth n x hx μ hU hGrowth
    have ht:=projector_euclidean_trace_scale n hd (μ:=μ') hr (show 0≤κ*6^n by positivity)
      hμGrowth (hZ.of_le (by simp)) hZ₂ hDZ₂
    have hEq:(∫⁻ q in C '' U,ENNReal.ofReal (‖Z' q‖^2)∂μ)=∫⁻ u,ENNReal.ofReal (‖Z u‖^2)∂μ' := by
      rw [←projector_sphereChart_lintegral x μ U]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=μ.comap C) hUmeas] with u hu
      change ENNReal.ofReal (‖Z' (C u)‖^2)=ENNReal.ofReal (‖Z u‖^2)
      rw [show Z' (C u)=Z u from (hInside u (hU hu)).1]
    rw [hEq,mul_assoc]
    exact ht.trans (add_le_add (mul_le_mul' le_rfl (hEu0.trans hY0)) (mul_le_mul' le_rfl (hEu1.trans hY1)))


theorem projectorVariable_chart_smoothing {x:V} (hx:‖x‖=1) {Y:V → V} (hY:ContDiff ℝ ∞ Y)
    {R r ε κ:ℝ} (hR:0<R) (hr:0<r) (hε:0<ε) (hε1:ε≤1) (hκ:0≤κ)
    (hSmall:R+ε*r≤1/16)
    (hSupport:∀q∈unitSphere n,q∉ball x R → radialTangentField Y q=0)
    (a:Fin (n+2)) {μ:Measure V} [IsFiniteMeasure μ] {U:Set (T x)} (hUmeas:MeasurableSet U) (hU:U⊆ball 0 (1/2))
    (hGrowth:∀q∈sphereVolumeChart x '' U,∀l,0<l → l≤6*r → μ (ball q l)≤ENNReal.ofReal (κ*l^n)) :
    ∃Z:V → ℝ,ContDiff ℝ ∞ Z ∧
      (∀q∈unitSphere n,q∉closedBall x (2*(R+ε*r)) → Z q=0 ∧ fderiv ℝ Z q=0) ∧
      (∫⁻ q,ENNReal.ofReal (‖Z q‖^2)∂sphereVolume n)≤
        (2:ℝ≥0∞)^(n+1)*(∫⁻ q,ENNReal.ofReal (‖radialTangentField Y q‖^2)∂sphereVolume n) ∧
      (∫⁻ q,ENNReal.ofReal (‖fderiv ℝ Z q‖^2)∂sphereVolume n)≤
        (2:ℝ≥0∞)^(n+1)*8*(∫⁻ q,ENNReal.ofReal (‖oneFormJetRep Y q‖^2)∂sphereVolume n) ∧
      (∫⁻ q in sphereVolumeChart x '' U,ENNReal.ofReal (‖Z q-tangentComponent Y a q‖^2)∂μ)≤
        ENNReal.ofReal (34*ε*(κ*6^n*r)/(volume (closedBall (0:T x) 1)).toReal)*8*
          (∫⁻ q,ENNReal.ofReal (‖oneFormJetRep Y q‖^2)∂sphereVolume n) := by
  obtain ⟨Z,hZ,hS,h₀,h₁,hE,_,_⟩:=projectorVariable_chart_smoothing_full hx hY hR hr hε hε1 hκ hSmall hSupport a hUmeas hU hGrowth
  exact ⟨Z,hZ,hS,h₀,h₁,hE⟩

end YauGap.Rotation
