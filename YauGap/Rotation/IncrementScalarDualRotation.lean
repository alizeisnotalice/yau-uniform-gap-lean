module
public import YauGap.Rotation.IncrementScalarPath
public import YauGap.Rotation.IncrementScalarInverse
public import YauGap.Hodge.StressNorm

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V
local notation "W" => Measure.real (roundVolume n) univ
set_option maxHeartbeats 1500000

theorem increment_scalar_rotation_physical
    (e:OrthonormalBasis (Fin (n+2)) ℝ V)(u:stabilizerCoordinates e (0:V))
    {f:V→ℝ}(hf:ContDiff ℝ ∞ f):
    (∫x,‖f (stabilizerValue 0 (stabilizerExp e 0 u) x)-f x‖^2∂sphereVolume n)≤
      ‖u‖^2*(∫x,‖roundGradient f x‖^2∂sphereVolume n):=by
  let R:=stabilizerValue (0:V) (stabilizerExp e 0 u)
  have hL:Continuous (fun x:V=>‖f (R x)-f x‖^2):=
    ((hf.continuous.comp R.continuous).sub hf.continuous).norm.pow _
  have hG:ContDiff ℝ ∞ (roundGradient f):=contDiff_iff_contDiffAt.mpr fun q=>
    contDiffAt_sphereProjectedGradient_of_contDiffAt hf.contDiffAt
  have hR:Continuous (fun x:V=>‖roundGradient f x‖^2):=hG.continuous.norm.pow _
  have h:=increment_scalar_rotation_path e u hf
  change (∫x:S,‖f (R x)-f x‖^2∂ρ)≤‖u‖^2*(∫x:S,‖roundGradient f x‖^2∂ρ) at h
  rw [integral_roundProbability_ambient _ hL.measurable,integral_roundProbability_ambient _ hR.measurable] at h
  have hPos:0<W⁻¹:=inv_pos.mpr (roundVolume_mass_pos n)
  apply (mul_le_mul_iff_of_pos_left hPos).mp
  simpa only [mul_left_comm (W⁻¹) (‖u‖^2),mul_assoc] using h

theorem increment_scalar_pullback_pair (U:G){a b:V→ℝ}(ha:Continuous a)(hb:Continuous b):
    (∫x,(a x-a (stabilizerValue 0 U⁻¹ x))*b x∂sphereVolume n)=
      ∫x,a x*(b x-b (stabilizerValue 0 U x))∂sphereVolume n:=by
  let R:=stabilizerValue (0:V) U
  let I:=stabilizerValue (0:V) U⁻¹
  let m:=sphereVolume n
  haveI:IsFiniteMeasure m:=finite_sphereVolume n
  have hAB:Integrable (fun x=>a x*b x) m:=by
    rw [show m=sphereVolume n from rfl,sphereVolume_eq_hausdorff_restrict]
    exact integrableOn_unitSphere_of_continuousAt fun _ _=>(ha.mul hb).continuousAt
  have hAI:Integrable (fun x=>a (I x)*b x) m:=by
    rw [show m=sphereVolume n from rfl,sphereVolume_eq_hausdorff_restrict]
    exact integrableOn_unitSphere_of_continuousAt fun _ _=>((ha.comp I.continuous).mul hb).continuousAt
  have hBR:Integrable (fun x=>a x*b (R x)) m:=by
    rw [show m=sphereVolume n from rfl,sphereVolume_eq_hausdorff_restrict]
    exact integrableOn_unitSphere_of_continuousAt fun _ _=>(ha.mul (hb.comp R.continuous)).continuousAt
  have he:(∫x,a (I x)*b x∂m)=∫x,a x*b (R x)∂m:=by
    have hP:=measurePreserving_rotationProbability U
    let F(x:S):ℝ:=a (I x)*b x
    have hF:Continuous F:=((ha.comp I.continuous).mul hb).comp continuous_subtypeVal
    have hEq:(∫x:S,F (rotationEvaluation x U)∂ρ)=∫x:S,F x∂ρ:=by
      rw [←integral_map hP.measurable.aemeasurable hF.aestronglyMeasurable,hP.map_eq]
    have hRinv(x:S):I (R x)=x:=by
      change stabilizerValue 0 U⁻¹ (stabilizerValue 0 U (x:V))=(x:V)
      exact (Unitary.linearIsometryEquiv U.1).symm_apply_apply _
    have he':(∫x:S,F (rotationEvaluation x U)∂ρ)=∫x:S,a x*b (R x)∂ρ:=integral_congr_ae (ae_of_all _ fun x=>by
      change a (I (R x))*b (R x)=_;rw [hRinv x])
    have hRI:=integral_roundProbability_ambient (fun x:V=>a x*b (R x))
      (ha.mul (hb.comp R.continuous)).measurable
    have hII:=integral_roundProbability_ambient (fun x:V=>a (I x)*b x)
      ((ha.comp I.continuous).mul hb).measurable
    rw [he',show (∫x:S,F x∂ρ)=∫x:S,a (I x)*b x∂ρ from rfl,hRI,hII] at hEq
    exact (mul_left_cancel₀ (inv_ne_zero (roundVolume_mass_pos n).ne') hEq).symm
  change (∫x,(a x-a (I x))*b x∂m)=∫x,a x*(b x-b (R x))∂m
  simp_rw [sub_mul,mul_sub]
  rw [integral_sub hAB hAI,integral_sub hAB hBR,he]

theorem increment_scalar_dual_rotation
    (e:OrthonormalBasis (Fin (n+2)) ℝ V)(u:stabilizerCoordinates e (0:V))
    {a b:V→ℝ}(ha:Continuous a)(hb:ContDiff ℝ ∞ b):
    |∫x,(a x-a (stabilizerValue 0 (stabilizerExp e 0 u)⁻¹ x))*b x∂sphereVolume n|≤
      (‖u‖*Real.sqrt (∫x,‖a x‖^2∂sphereVolume n))*
        Real.sqrt (∫x,‖roundGradient b x‖^2∂sphereVolume n):=by
  let U:=stabilizerExp e (0:V) u
  let R:=stabilizerValue 0 U
  let m:=sphereVolume n
  haveI:IsFiniteMeasure m:=finite_sphereVolume n
  rw [increment_scalar_pullback_pair U ha hb.continuous]
  have hA:MemLp a 2 m:=(memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mpr (by
    rw [show m=sphereVolume n from rfl,sphereVolume_eq_hausdorff_restrict]
    exact integrableOn_unitSphere_of_continuousAt fun _ _=>(ha.norm.pow 2).continuousAt)
  have hBC:Continuous (fun x:V=>b x-b (R x)):=hb.continuous.sub (hb.continuous.comp R.continuous)
  have hB:MemLp (fun x:V=>b x-b (R x)) 2 m:=(memLp_two_iff_integrable_sq_norm hBC.aestronglyMeasurable).mpr (by
    rw [show m=sphereVolume n from rfl,sphereVolume_eq_hausdorff_restrict]
    exact integrableOn_unitSphere_of_continuousAt fun _ _=>(hBC.norm.pow 2).continuousAt)
  have hCS:=abs_integral_inner_le_sq hA hB
  simp only [Real.inner_apply,conj_trivial] at hCS
  have hP:=increment_scalar_rotation_physical e u hb
  change (∫x,‖b (R x)-b x‖^2∂m)≤‖u‖^2*(∫x,‖roundGradient b x‖^2∂m) at hP
  simp_rw [norm_sub_rev (b (R _)) (b _)] at hP
  have hp':Real.sqrt (∫x,‖b x-b (R x)‖^2∂m)≤
      ‖u‖*Real.sqrt (∫x,‖roundGradient b x‖^2∂m):=by
    refine (Real.sqrt_le_sqrt hP).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  exact hCS.trans ((mul_le_mul_of_nonneg_left hp' (Real.sqrt_nonneg _)).trans_eq (by ring))

end YauGap.Rotation
