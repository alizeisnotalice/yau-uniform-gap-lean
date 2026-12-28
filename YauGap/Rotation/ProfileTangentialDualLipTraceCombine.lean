module
public import YauGap.Rotation.ProfileTangentialDualLipProfileBound

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace Classical
namespace YauGap.Rotation
open Geometry Hodge YauGap.Limit YauGap.Sampling
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Exact complete intrinsic gradient of the original same compact
potential. The measurable tangent part is projected at the actual
output surface, and the signed normal part is added before taking
the norm. -/
theorem profileLipTraceGradient_combined_bound {M O:Set V}(hM:Hypersurface M)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    (weight t d:ℝ)(k:ℝ→ℝ)(G:V→ℝ)(hG:Measurable G)
    (hTme:AEStronglyMeasurable (fun x=>d•actualCompactLipTangent M weight t k G (intrinsicTraceGradient M G) x)
      ((ENNReal.ofReal d•surfaceMeasure M).restrict O))
    (hTi:Integrable (fun x=>‖d•actualCompactLipTangent M weight t k G (intrinsicTraceGradient M G) x‖^2)
      ((ENNReal.ofReal d•surfaceMeasure M).restrict O))
    (hNi:Integrable (fun x=>‖d•profileNormalPhysical M c weight t k G x‖^2)
      ((ENNReal.ofReal d•surfaceMeasure M).restrict O)):
    Integrable (fun x=>‖d•actualCompactLipTrace M c weight t k G (intrinsicTraceGradient M G) x‖^2)
      ((ENNReal.ofReal d•surfaceMeasure M).restrict O)∧
    (∫x,‖d•actualCompactLipTrace M c weight t k G (intrinsicTraceGradient M G) x‖^2∂(ENNReal.ofReal d•surfaceMeasure M).restrict O)≤
      2*(∫x,‖d•actualCompactLipTangent M weight t k G (intrinsicTraceGradient M G) x‖^2∂(ENNReal.ofReal d•surfaceMeasure M).restrict O)+
      2*(∫x,‖d•profileNormalPhysical M c weight t k G x‖^2∂(ENNReal.ofReal d•surfaceMeasure M).restrict O):=by
  let μ:Measure V:=(ENNReal.ofReal d•surfaceMeasure M).restrict O
  let T(x:V):V:=d•actualCompactLipTangent M weight t k G (intrinsicTraceGradient M G) x
  let N(x:V):V:=d•profileNormalPhysical M c weight t k G x
  let P(x:V):V:=d•actualCompactLipTrace M c weight t k G (intrinsicTraceGradient M G) x
  have he(x:V):P x=-(surfaceTangent M x (T x))+N x:=by
    unfold P T N profileNormalPhysical actualCompactLipTrace
    rw [smul_add,smul_neg,map_smul]
  have hNm:Measurable N:=( (measurable_const (a:=d)).smul (profileNormalPhysical_measurable hM hc weight t k hG))
  have hPme:AEStronglyMeasurable P μ:=by
    have hh: AEMeasurable (fun x:V=>surfaceTangent M x (T x)) μ:=
      (surfaceTangent_joint_measurable_projDist hM).comp_aemeasurable (measurable_id.aemeasurable.prodMk hTme.aemeasurable)
    have hm: AEStronglyMeasurable (fun x=>-(surfaceTangent M x (T x))+N x) μ:=
      hh.aestronglyMeasurable.neg.add hNm.aestronglyMeasurable
    exact hm.congr (ae_of_all _ fun x=>(he x).symm)
  have hMe:∀ᵐ y∂μ,y∈M:=ae_restrict_of_ae
    (Measure.ae_smul_measure (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet) _)
  have hle:∀ᵐ x∂μ,‖P x‖^2≤2*‖T x‖^2+2*‖N x‖^2:=by
    filter_upwards [hMe] with x hx
    rw [he]
    have h:(‖-surfaceTangent M x (T x)+N x‖:ℝ)≤‖T x‖+‖N x‖:=by
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg]
      exact add_le_add (surfaceTangent_norm_le hM hx _) le_rfl
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by nlinarith [sq_nonneg (‖T x‖-‖N x‖)])
  change Integrable (fun x=>‖T x‖^2) μ at hTi
  change Integrable (fun x=>‖N x‖^2) μ at hNi
  have hS:Integrable (fun x=>2*‖T x‖^2+2*‖N x‖^2) μ:=(hTi.const_mul 2).add (hNi.const_mul 2)
  have hPi:Integrable (fun x=>‖P x‖^2) μ:=by
    apply hS.mono' (hPme.norm.pow 2)
    filter_upwards [hle] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨hPi,?_⟩
  calc
    _≤∫x,2*‖T x‖^2+2*‖N x‖^2∂μ:=integral_mono_ae hPi hS hle
    _=_:=by rw [integral_add (hTi.const_mul 2) (hNi.const_mul 2),integral_const_mul,integral_const_mul]

end YauGap.Rotation
