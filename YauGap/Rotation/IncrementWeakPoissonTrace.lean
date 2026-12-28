module
public import YauGap.Rotation.IncrementWeakPoissonLoad

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace MeasureTheory ENNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Limit
namespace YauGap.Rotation
variable {n:ℕ}{M:Set (LocalAmbient n)}
local notation "V" => LocalAmbient n

theorem increment_poisson_gradient_of_trace (hM:Hypersurface M)(G:Lp ℝ 2 (surfaceMeasure M))
    {P:Set V}(hP:MeasurableSet P)
    (hSupp:∀ᵐ q∂surfaceMeasure M,q∉P→G q=0)
    {C:ℝ}(hC:0≤C)
    (hTrace:∀ f:CenteredSphereTests n,
      ∫q in P,f.val.val q^2 ∂surfaceMeasure M ≤ C*‖sideGradientL2 (unitSphere n) (centeredSphereJetIn n f).val‖^2):
    ‖sphereGradientVolume n (spherePoissonJet hM G)‖≤Real.sqrt C*‖G‖:=by
  apply increment_poisson_gradient_of_load hM G (by positivity)
  intro f
  let a:=f.val.val
  let hf:=SmoothSphereTests.smooth f.val
  have hG:MemLp (G:V→ℝ) 2 (surfaceMeasure M):=Lp.memLp G
  have ha:=memLp_surface hM hf.continuous
  have hEq:⟪G,centeredSurfaceRestriction hM f⟫_ℝ=∫q,G q*a q∂surfaceMeasure M:=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [surfaceL2_ae hM a hf.continuous] with q hq
    change ⟪G q,surfaceL2 hM a hf.continuous q⟫_ℝ=_
    rw [hq,Real.inner_apply,mul_comm]
  have hR:(∫q,G q*a q∂surfaceMeasure M)=∫q in P,G q*a q∂surfaceMeasure M:=by
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hSupp] with q hq hqP
    rw [hq hqP,zero_mul]
  have hGN:∫q,G q^2∂surfaceMeasure M=‖G‖^2:=by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    exact ae_of_all _ fun q=>by simp [Real.inner_apply,pow_two]
  have hGpart:(∫q in P,G q^2∂surfaceMeasure M)≤‖G‖^2:=by
    rw [←hGN]
    exact setIntegral_le_integral (hG.integrable_sq) (Eventually.of_forall fun q=>sq_nonneg _)
  have hT:=hTrace f
  change (∫q in P,a q^2∂surfaceMeasure M)≤C*‖sideGradientL2 (unitSphere n) (centeredSphereJetIn n f).val‖^2 at hT
  rw [hEq,hR,←Real.norm_eq_abs]
  calc
    _≤Real.sqrt (∫q in P,G q^2∂surfaceMeasure M)*Real.sqrt (∫q in P,a q^2∂surfaceMeasure M):=
      increment_integral_mul_Cauchy (hG.mono_measure Measure.restrict_le_self) (ha.mono_measure Measure.restrict_le_self)
    _≤Real.sqrt (‖G‖^2)*Real.sqrt (C*‖sideGradientL2 (unitSphere n) (centeredSphereJetIn n f).val‖^2):=
      mul_le_mul (Real.sqrt_le_sqrt hGpart) (Real.sqrt_le_sqrt hT) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _=Real.sqrt C*‖G‖*‖sideGradientL2 (unitSphere n) (centeredSphereJetIn n f).val‖:=by
      rw [Real.sqrt_mul hC,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
      ring

end YauGap.Rotation
