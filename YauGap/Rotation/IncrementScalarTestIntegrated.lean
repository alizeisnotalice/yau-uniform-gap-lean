module
public import YauGap.Rotation.IncrementScalarTestBudget
public import YauGap.Rotation.IncrementTensorComponentLoad
public import YauGap.Rotation.AngularScaleGeometryTraceReal

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
set_option maxHeartbeats 1800000

theorem increment_gradientJet_components {b:V→ℝ}(hb:ContDiff ℝ ∞ b):
    let J:=‖oneFormJetL2 (gradient b) (smooth_gradient_contDiff hb)‖^2
    (∫q,‖roundGradient b q‖^2∂sphereVolume n)≤J∧
    (∫q,‖covariantCoordinates (covariantDerivative (gradient b) q)‖^2∂sphereVolume n)≤J:=by
  dsimp only
  let hY:=smooth_gradient_contDiff hb
  obtain ⟨hV,hD⟩:=angularScale_trace_volume_integrable hY
  have hEq:(∫q,‖roundGradient b q‖^2∂sphereVolume n)=∫q,‖radialTangentField (gradient b) q‖^2∂sphereVolume n:=by
    apply integral_congr_ae
    have hS:∀ᵐ q:V∂sphereVolume n,‖q‖=1:=by
      rw [sphereVolume_eq_hausdorff_restrict]
      filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with q hq
      exact mem_sphere_zero_iff_norm.mp hq
    filter_upwards [hS] with q hq
    change ‖roundGradient b q‖^2=‖radialTangentField (gradient b) q‖^2
    rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one hq];rfl
  have he:(fun q:V=>‖covariantCoordinates (covariantDerivative (gradient b) q)‖^2)=
    covariantEnergy (gradient b):=by funext q;rw [covariantCoordinates_norm_sq,covariantEnergy]
  rw [hEq,he,oneFormJetL2_norm_sq hY]
  rw [integral_add hV hD]
  exact ⟨le_add_of_nonneg_right (integral_nonneg fun _=>tensorNormSquared_nonneg _),
    le_add_of_nonneg_left (integral_nonneg fun _=>sq_nonneg _)⟩

theorem increment_scalarDivTest_integrated {b:V→ℝ}(hb:ContDiff ℝ ∞ b)(v:V)(hv:‖v‖≤1):
    let A:=∫q,‖roundGradient b q‖^2∂sphereVolume n
    let B:=∫q,‖b q‖^2∂sphereVolume n
    let J:=‖oneFormJetL2 (gradient b) (smooth_gradient_contDiff hb)‖^2
    let φ:=incrementScalarDivTest b v
    (∫q,‖φ q‖^2∂sphereVolume n)≤2*(A+((n:ℝ)-1)^2*B) ∧
    (∫q,‖roundGradient φ q‖^2∂sphereVolume n)≤
      3*(‖actualTensorColumnCLM v‖^2*J+(n:ℝ)^2*A+
      4*((n:ℝ)-1)^2*B):=by
  dsimp only
  let φ:=incrementScalarDivTest b v
  have hφ:=increment_scalarDivTest_smooth hb v
  have hG:ContDiff ℝ ∞ (roundGradient b):=contDiff_iff_contDiffAt.mpr fun q=>contDiffAt_sphereProjectedGradient_of_contDiffAt hb.contDiffAt
  have hP:ContDiff ℝ ∞ (roundGradient φ):=contDiff_iff_contDiffAt.mpr fun q=>contDiffAt_sphereProjectedGradient_of_contDiffAt hφ.contDiffAt
  let m:=sphereVolume n
  have hA:Integrable (fun q:V=>‖roundGradient b q‖^2) m:=increment_smooth_integrable (hG.continuous.norm.pow 2)
  have hB:Integrable (fun q:V=>‖b q‖^2) m:=increment_smooth_integrable (hb.continuous.norm.pow 2)
  have hD:Integrable (fun q:V=>‖covariantCoordinates (covariantDerivative (gradient b) q)‖^2) m:=by
    apply (angularScale_trace_volume_integrable (smooth_gradient_contDiff hb)).2.congr
    exact ae_of_all _ fun q=>by change covariantEnergy (gradient b) q=‖covariantCoordinates (covariantDerivative (gradient b) q)‖^2;rw [covariantCoordinates_norm_sq];rfl
  have hSphere:∀ᵐ q:V∂m,‖q‖=1:=by
    rw [show m=sphereVolume n from rfl,sphereVolume_eq_hausdorff_restrict]
    filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with q hq
    exact mem_sphere_zero_iff_norm.mp hq
  constructor
  · have hR:Integrable (fun q:V=>‖roundGradient b q‖^2+((n:ℝ)-1)^2*‖b q‖^2) m:=hA.add (hB.const_mul _)
    have h:=integral_mono_ae (increment_smooth_integrable (hφ.continuous.norm.pow 2)) (hR.const_mul 2)
      (by filter_upwards [hSphere] with q hq;exact (increment_scalarDivTest_point_budget hb v hv hq).1)
    change (∫q,‖φ q‖^2∂m)≤∫q,2*(‖roundGradient b q‖^2+((n:ℝ)-1)^2*‖b q‖^2)∂m at h
    rw [integral_const_mul,integral_add hA (hB.const_mul _),integral_const_mul] at h
    exact h
  · let K:=‖actualTensorColumnCLM v‖^2
    have hd:Integrable (fun q:V=>K*‖covariantCoordinates (covariantDerivative (gradient b) q)‖^2) m:=hD.const_mul _
    have ha:Integrable (fun q:V=>(n:ℝ)^2*‖roundGradient b q‖^2) m:=hA.const_mul _
    have hc:Integrable (fun q:V=>4*((n:ℝ)-1)^2*‖b q‖^2) m:=hB.const_mul _
    have hDA:Integrable (fun q:V=>K*‖covariantCoordinates (covariantDerivative (gradient b) q)‖^2+
      (n:ℝ)^2*‖roundGradient b q‖^2) m:=hd.add ha
    have hR:Integrable (fun q:V=>K*‖covariantCoordinates (covariantDerivative (gradient b) q)‖^2+
      (n:ℝ)^2*‖roundGradient b q‖^2+4*((n:ℝ)-1)^2*‖b q‖^2) m:=hDA.add hc
    have h:=integral_mono_ae (increment_smooth_integrable (hP.continuous.norm.pow 2)) (hR.const_mul 3)
      (by filter_upwards [hSphere] with q hq;exact (increment_scalarDivTest_point_budget hb v hv hq).2)
    change (∫q,‖roundGradient φ q‖^2∂m)≤∫q,3*(K*‖covariantCoordinates (covariantDerivative (gradient b) q)‖^2+
      (n:ℝ)^2*‖roundGradient b q‖^2+4*((n:ℝ)-1)^2*‖b q‖^2)∂m at h
    rw [integral_const_mul,integral_add hDA hc,integral_add hd ha,integral_const_mul,
      integral_const_mul,integral_const_mul] at h
    refine h.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ le_rfl) le_rfl) (by norm_num))
    exact mul_le_mul_of_nonneg_left (increment_gradientJet_components hb).2 (sq_nonneg _)

end YauGap.Rotation
