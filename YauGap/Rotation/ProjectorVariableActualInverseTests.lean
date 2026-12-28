module
public import YauGap.Rotation.ProjectorVariableActualProfileMultiplier
public import YauGap.Rotation.IncrementFixedComponentReceiver
public import YauGap.Rotation.IncrementLowerOrderJet
public import YauGap.Rotation.IncrementScalarTestIntegrated
public import YauGap.Rotation.IncrementTestTrace

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

def projectorVariableGradientComponent (b:V→ℝ) (k:Fin (n+2)) (q:V):ℝ:=
  ⟪coordinateVector k,roundGradient b q⟫_ℝ

theorem projectorVariable_gradientComponent_smooth {b:V→ℝ} (hb:ContDiff ℝ ∞ b) (k:Fin (n+2)):
    ContDiff ℝ ∞ (projectorVariableGradientComponent b k):=by
  have hG:ContDiff ℝ ∞ (roundGradient b):=contDiff_iff_contDiffAt.mpr fun q=>contDiffAt_sphereProjectedGradient_of_contDiffAt hb.contDiffAt
  exact (innerSL ℝ (coordinateVector k)).contDiff.comp hG

/-- Each actual ambient coordinate of the inverse test gradient has
the required scale-small L² value and uniformly bounded intrinsic
first derivative; the latter uses the already proved Hessian jet. -/
theorem projectorVariable_gradientComponent_budget {b:V→ℝ} (hb:ContDiff ℝ ∞ b) (k:Fin (n+2)):
    let A:=∫q,‖roundGradient b q‖^2∂sphereVolume n
    let J:=‖oneFormJetL2 (gradient b) (smooth_gradient_contDiff hb)‖^2
    (∫q,(projectorVariableGradientComponent b k q)^2∂sphereVolume n)≤A ∧
    (∫q,‖roundGradient (projectorVariableGradientComponent b k) q‖^2∂sphereVolume n)≤2*(J+A):=by
  intro A J
  let e:V:=coordinateVector k
  have he:‖e‖=1:=(EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one k
  let f:=projectorVariableGradientComponent b k
  have hf:=projectorVariable_gradientComponent_smooth hb k
  have hG:ContDiff ℝ ∞ (roundGradient b):=contDiff_iff_contDiffAt.mpr fun q=>contDiffAt_sphereProjectedGradient_of_contDiffAt hb.contDiffAt
  have hF:ContDiff ℝ ∞ (roundGradient f):=contDiff_iff_contDiffAt.mpr fun q=>contDiffAt_sphereProjectedGradient_of_contDiffAt hf.contDiffAt
  have hA:Integrable (fun q=>‖roundGradient b q‖^2) (sphereVolume n):=increment_smooth_integrable (hG.continuous.norm.pow 2)
  have hD:Integrable (fun q:V=>‖covariantCoordinates (covariantDerivative (gradient b) q)‖^2) (sphereVolume n):=by
    apply (angularScale_trace_volume_integrable (smooth_gradient_contDiff hb)).2.congr
    exact ae_of_all _ fun q=>by change covariantEnergy (gradient b) q=‖covariantCoordinates (covariantDerivative (gradient b) q)‖^2;rw [covariantCoordinates_norm_sq];rfl
  have hS:∀ᵐ q∂sphereVolume n,q∈unitSphere n:=ae_restrict_mem (μ:=(μHE[n+1]:Measure V)) (isCompact_unitSphere n).measurableSet
  constructor
  · apply integral_mono_ae (increment_smooth_integrable (hf.continuous.pow 2)) hA
    filter_upwards [] with q
    have h:|f q|≤‖roundGradient b q‖:=(abs_real_inner_le_norm _ _).trans_eq (by rw [he,one_mul])
    change f q^2≤_
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  · have hPoint (q:V) (hq:‖q‖=1): ‖roundGradient f q‖^2≤
        2*(‖covariantCoordinates (covariantDerivative (gradient b) q)‖^2+‖roundGradient b q‖^2):=by
      have hTe:covariantDerivative (gradient b) q (roundProjection q e)=covariantDerivative (gradient b) q e:=by
        rw [roundProjection,map_sub,map_smul,covariantDerivative_position,smul_zero,sub_zero]
      have hT:‖covariantDerivative (gradient b) q e‖≤‖covariantCoordinates (covariantDerivative (gradient b) q)‖:=by
        rw [←actualTensorColumnCLM_coords]
        exact ((actualTensorColumnCLM e).le_opNorm _).trans
          ((mul_le_mul_of_nonneg_right ((incrementTensorColumn_opNorm_le e).trans_eq he) (norm_nonneg _)).trans_eq (one_mul _))
      have hI:|⟪e,q⟫_ℝ|≤1:=(abs_real_inner_le_norm _ _).trans_eq (by rw [he,hq,mul_one])
      have hN:‖roundGradient f q‖≤‖covariantCoordinates (covariantDerivative (gradient b) q)‖+‖roundGradient b q‖:=by
        rw [show f=(fun y=>⟪e,roundGradient b y⟫_ℝ) from rfl,increment_gradient_component hb e hq,hTe]
        exact (norm_sub_le _ _).trans (add_le_add hT (by rw [norm_smul,Real.norm_eq_abs];exact (mul_le_mul_of_nonneg_right hI (norm_nonneg _)).trans_eq (one_mul _)))
      exact (pow_le_pow_left₀ (norm_nonneg _) hN 2).trans (by nlinarith only [sq_nonneg (‖covariantCoordinates (covariantDerivative (gradient b) q)‖-‖roundGradient b q‖)])
    calc
      _≤∫q,2*(‖covariantCoordinates (covariantDerivative (gradient b) q)‖^2+‖roundGradient b q‖^2)∂sphereVolume n:=by
        apply integral_mono_ae (increment_smooth_integrable (hF.continuous.norm.pow 2)) ((hD.add hA).const_mul _)
        filter_upwards [hS] with q hq
        exact hPoint q hq
      _=2*((∫q,‖covariantCoordinates (covariantDerivative (gradient b) q)‖^2∂sphereVolume n)+A):=by
        rw [integral_const_mul,integral_add hD hA]
      _≤_:=mul_le_mul_of_nonneg_left (add_le_add_left (increment_gradientJet_components hb).2 _) (by norm_num)

/-- Multiplying an actual scalar H1 test by one of the fixed ambient
basis vectors gives a genuine smooth field with scale-small L² value
and uniformly controlled one-form jet. -/
theorem projectorVariable_scalar_coordinate_vector_budget (n:ℕ):
    ∃C:ℝ,0<C∧∀k:Fin (n+2),∀f:LocalAmbient n→ℝ,ContDiff ℝ ∞ f→
      let Y(q:LocalAmbient n):=f q•coordinateVector k
      (∫q,‖radialTangentField Y q‖^2∂sphereVolume n)≤C*(∫q,(f q)^2∂sphereVolume n) ∧
      (∫q,‖oneFormJetRep Y q‖^2∂sphereVolume n)≤C*((∫q,(f q)^2∂sphereVolume n)+
        (∫q,‖roundGradient f q‖^2∂sphereVolume n)) := by
  let E (k:Fin (n+2)) (_:LocalAmbient n):LocalAmbient n:=coordinateVector k
  have hE k:ContDiff ℝ ∞ (E k):=contDiff_const
  have hB k:∃A:ℝ,∀q∈unitSphere n,‖oneFormJetRep (E k) q‖^2≤A:=by
    obtain ⟨A,hA⟩:=(isCompact_sphere (0:LocalAmbient n) 1).bddAbove_image (f:=fun q=>‖oneFormJetRep (E k) q‖^2)
      ((continuousOn_oneFormJetRep (hE k)).norm.pow 2)
    exact ⟨A,fun q hq=>hA (mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr hq))⟩
  choose A hA using hB
  let B:=4+∑k:Fin (n+2),|A k|
  have hB:0<B:=by dsimp[B];positivity
  have hBound k q (hq:q∈unitSphere n):‖oneFormJetRep (E k) q‖^2≤B:=by
    have hh:=Finset.single_le_sum (f:=fun k=>|A k|) (fun _ _=>abs_nonneg _) (Finset.mem_univ k)
    dsimp[B];linarith only [hA k q hq,le_abs_self (A k),hh]
  refine ⟨2*B,by positivity,?_⟩
  intro k f hf Y
  have hY:ContDiff ℝ ∞ Y:=hf.smul (hE k)
  have hI:Integrable (fun q=>f q^2) (sphereVolume n):=increment_smooth_integrable (hf.continuous.pow 2)
  have hG:ContDiff ℝ ∞ (roundGradient f):=contDiff_iff_contDiffAt.mpr fun q=>contDiffAt_sphereProjectedGradient_of_contDiffAt hf.contDiffAt
  have hGI:Integrable (fun q=>‖roundGradient f q‖^2) (sphereVolume n):=increment_smooth_integrable (hG.continuous.norm.pow 2)
  have hS:∀ᵐ q∂sphereVolume n,q∈unitSphere n:=ae_restrict_mem (μ:=(μHE[n+1]:Measure (LocalAmbient n))) (isCompact_unitSphere n).measurableSet
  constructor
  · calc
      _≤∫q,4*(f q)^2∂sphereVolume n:=by
        apply integral_mono_ae ((projectorVariable_radialValue_memLp hY).integrable_norm_pow (by decide)) (hI.const_mul _)
        filter_upwards [hS] with q hq
        rw [show Y=(fun q=>f q•E k q) from rfl,radialTangentField_smul]
        change ‖radialExtension f q•radialTangentField (E k) q‖^2≤_
        rw [radialExtension,Function.comp_apply,radialRetraction_eq_self_of_norm_eq_one hq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
        have he:‖(coordinateVector k : LocalAmbient n)‖=1:=(EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one k
        have hN:‖radialTangentField (E k) q‖≤2:=by
          rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one hq]
          exact (projectorVariable_roundProjection_norm hq (E k q)).trans_eq (by change 2*‖(coordinateVector k:LocalAmbient n)‖=2;rw [he,mul_one])
        have hsq:=pow_le_pow_left₀ (norm_nonneg _) hN 2
        nlinarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg (f q))]
      _=4*(∫q,(f q)^2∂sphereVolume n):=integral_const_mul _ _
      _≤_:=mul_le_mul_of_nonneg_right (by dsimp[B];nlinarith only [Finset.sum_nonneg (s:=Finset.univ) (fun k _=>abs_nonneg (A k))])
        (integral_nonneg fun _=>sq_nonneg _)
  · calc
      _≤∫q,2*B*((f q)^2+‖roundGradient f q‖^2)∂sphereVolume n:=by
        apply integral_mono_ae ((memLp_oneFormJetRep hY).integrable_norm_pow (by decide)) ((hI.add hGI).const_mul _)
        filter_upwards [hS] with q hq
        exact (incrementRankTest_product_jet hf (hE k) hq).trans
          ((mul_le_mul_of_nonneg_left (hBound k q hq) (by positivity)).trans_eq (by simp only [Pi.add_apply];ring))
      _=_:=by rw [integral_const_mul,integral_add hI hGI]

end YauGap.Rotation
