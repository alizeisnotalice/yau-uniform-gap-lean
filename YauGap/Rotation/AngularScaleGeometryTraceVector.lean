module
public import YauGap.Rotation.AngularScaleGeometryTraceCover
public import YauGap.Hodge.CoordinateTrace

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators Classical
namespace YauGap.Rotation
open Geometry Hodge Harmonic Sampling

variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem angularScale_tangentComponent_norm_sum (Y:V→V){q:V}(hq:‖q‖=1):
    ENNReal.ofReal (‖radialTangentField Y q‖^2)=
      ∑a:Fin (n+2),ENNReal.ofReal (‖tangentComponent Y a q‖^2):=by
  rw [←(EuclideanSpace.basisFun (Fin (n+2)) ℝ).sum_sq_inner_right (radialTangentField Y q),
    ENNReal.ofReal_sum_of_nonneg (fun i _=>sq_nonneg _)]
  apply Finset.sum_congr rfl
  intro a _
  rw [Real.norm_eq_abs,sq_abs,tangentComponent_eq Y a hq]

theorem angularScale_tangentComponent_grad_bound {Y:V→V}(hY:ContDiff ℝ ∞ Y)
    (i:Fin (n+2)){q:V}(hq:‖q‖=1):
    ENNReal.ofReal (‖sphereVolumeGradient (tangentComponent Y i) q‖^2)≤
      2*ENNReal.ofReal (‖oneFormJetRep Y q‖^2):=by
  change ENNReal.ofReal (‖roundGradient (tangentComponent Y i) q‖^2)≤_
  calc
    _≤ENNReal.ofReal (2*(covariantEnergy Y q+‖radialTangentField Y q‖^2)):=
      ENNReal.ofReal_le_ofReal (norm_roundGradient_tangentComponent_sq_le hY i hq)
    _=ENNReal.ofReal (2*‖oneFormJetRep Y q‖^2):=by rw [oneFormJetRep_norm_sq,add_comm (covariantEnergy Y q)]
    _=_:=by rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)];norm_num

/-- Actual global localized trace for every smooth tangent vector
test (represented by arbitrary smooth ambient Y), with the literal
covariant one-form energy. The h-weighted jet includes the lower-order
field energy, which is harmless for h≤1. No tangent chart model or
uniform derivative of the moving normal is assumed. -/
theorem angularScale_trace_global_tangent (n:ℕ):
    ∃ C:ℝ,0<C∧∀ {U O:Set (LocalAmbient n)}(hU:MeasurableSet U)(hO:MeasurableSet O)(hUS:U⊆unitSphere n)
      (μ:Measure (LocalAmbient n))[IsFiniteMeasure μ]
    {h κ:ℝ},0<h→h≤1/8→0≤κ→(∀x∈U,closedBall x (3*h)⊆O)→
    (∀q∈U,∀s,0<s→s≤6*h→μ (ball q s)≤ENNReal.ofReal (κ*s^n))→
    ∀ {Y:LocalAmbient n→LocalAmbient n},ContDiff ℝ ∞ Y→
    (∫⁻ q in U,ENNReal.ofReal (‖radialTangentField Y q‖^2)∂μ)≤
      ENNReal.ofReal (C*κ/h)*(∫⁻ q in O,ENNReal.ofReal (‖radialTangentField Y q‖^2)∂sphereVolume n)+
      ENNReal.ofReal (C*κ*h)*(∫⁻ q in O,ENNReal.ofReal (‖oneFormJetRep Y q‖^2)∂sphereVolume n):=by
  obtain ⟨C,hC,hTrace⟩:=angularScale_trace_global_scalar n
  refine ⟨2*(n+2:ℝ)*C,by positivity,?_⟩
  intro U O hU hO hUS μ _ h κ hh hhSmall hκ hSub hGrowth Y hY
  let a:ℝ≥0∞:=ENNReal.ofReal (C*κ/h)
  let b:ℝ≥0∞:=ENNReal.ofReal (C*κ*h)
  let f (i:Fin (n+2))(q:LocalAmbient n):=ENNReal.ofReal (‖tangentComponent Y i q‖^2)
  let g (i:Fin (n+2))(q:LocalAmbient n):=ENNReal.ofReal (‖sphereVolumeGradient (tangentComponent Y i) q‖^2)
  let V₀:=∫⁻ q in O,ENNReal.ofReal (‖radialTangentField Y q‖^2)∂sphereVolume n
  let V₁:=∫⁻ q in O,ENNReal.ofReal (‖oneFormJetRep Y q‖^2)∂sphereVolume n
  have hF(i:Fin (n+2)):Measurable (f i):=(contDiff_tangentComponent hY i).continuous.norm.pow 2 |>.measurable.ennreal_ofReal
  have hG(i:Fin (n+2)):Measurable (g i):=
    (continuous_sphereVolumeGradient _ ((contDiff_tangentComponent hY i).of_le (by simp))).norm.pow 2 |>.measurable.ennreal_ofReal
  have hUeq:(∫⁻ q in U,ENNReal.ofReal (‖radialTangentField Y q‖^2)∂μ)=∑i,∫⁻ q in U,f i q∂μ:=by
    rw [←lintegral_finsetSum _ (fun i _=>hF i)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hU] with q hq
    exact angularScale_tangentComponent_norm_sum Y (hUS hq)
  have hS:∀ᵐ q∂(sphereVolume n).restrict O,‖q‖=1:=by
    apply ae_restrict_of_ae
    rw [sphereVolume_eq_hausdorff_restrict]
    filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with q hq
    exact mem_sphere_zero_iff_norm.mp hq
  have hVeq:(∑i,∫⁻ q in O,f i q∂sphereVolume n)=V₀:=by
    rw [←lintegral_finsetSum _ (fun i _=>hF i)]
    apply lintegral_congr_ae
    filter_upwards [hS] with q hq
    exact (angularScale_tangentComponent_norm_sum Y hq).symm
  have hJ(i:Fin (n+2)):(∫⁻ q in O,g i q∂sphereVolume n)≤2*V₁:=by
    calc
      _≤∫⁻ q in O,2*ENNReal.ofReal (‖oneFormJetRep Y q‖^2)∂sphereVolume n:=by
        apply lintegral_mono_ae
        filter_upwards [hS] with q hq
        exact angularScale_tangentComponent_grad_bound hY i hq
      _=_:=lintegral_const_mul' _ _ (by norm_num)
  have hJsum:(∑i,∫⁻ q in O,g i q∂sphereVolume n)≤(2*(n+2:ℝ≥0∞))*V₁:=by
    calc
      _≤∑_i:Fin (n+2),2*V₁:=Finset.sum_le_sum (fun i _=>hJ i)
      _=_:=by rw [Finset.sum_const,nsmul_eq_mul];simp;ring
  have hP(i:Fin (n+2)):(∫⁻ q in U,f i q∂μ)≤a*(∫⁻ q in O,f i q∂sphereVolume n)+b*(∫⁻ q in O,g i q∂sphereVolume n):=
    hTrace hU hO hUS μ hh hhSmall hκ hSub hGrowth ((contDiff_tangentComponent hY i).of_le (by simp))
  rw [hUeq]
  refine (Finset.sum_le_sum (fun i _=>hP i)).trans ?_
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hVeq]
  refine (add_le_add le_rfl (mul_le_mul_right hJsum _)).trans ?_
  rw [←mul_assoc]
  have hCoeff: (2*(n+2:ℝ≥0∞))=ENNReal.ofReal (2*(n+2:ℝ)):=by
    have H:=ENNReal.ofReal_natCast (2*(n+2))
    push_cast at H
    exact H.symm
  rw [hCoeff]
  dsimp only [a,b,V₀,V₁]
  rw [←ENNReal.ofReal_mul (by positivity)]
  apply add_le_add
  · apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by nlinarith [show (0:ℝ)≤n by positivity]) hκ) hh.le
  · exact le_of_eq (by congr 2 <;> ring)

end YauGap.Rotation
