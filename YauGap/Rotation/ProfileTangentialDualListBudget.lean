module
public import YauGap.Rotation.ProfileTangentialDualProfileBound

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal Classical
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The two leading input budgets cost no factor depending on the
number or derivatives of the profile list. -/
theorem profileList_surface_budget {M P:Set V}(hM:Hypersurface M)
    {c:ℝ}(χ f:V→ℝ)(hχ:ContDiff ℝ 1 χ)(hf:Continuous f)
    {ι:Type*}(J:Finset ι)(Φ:ι→ℝ→ℝ)(hΦ:∀m,Continuous (Φ m))
    (hList:∀t,(∑m∈J,(Φ m t)^2)≤1):
    (∑m∈J,∫y,‖χ y*Φ m (f y)‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict P)≤
      ∫y,‖χ y‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict P ∧
    (∑m∈J,∫y,‖Φ m (f y)•surfaceGradient M χ y‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict P)≤
      ∫y,‖surfaceGradient M χ y‖^2∂(ENNReal.ofReal c•surfaceMeasure M).restrict P:=by
  let μ:Measure V:=(ENNReal.ofReal c•surfaceMeasure M).restrict P
  have hi (g:V→ℝ)(hg:ContinuousOn g M):Integrable g μ:=
    ((surface_integrable_of_continuousOn hM hg).smul_measure ENNReal.ofReal_ne_top).restrict
  have hgrad:ContinuousOn (surfaceGradient M χ) M:=continuousOn_surfaceGradient hM.2.2.2.1 hχ
  have hGi (m:ι):Integrable (fun y=>‖χ y*Φ m (f y)‖^2) μ:=
    hi _ ((hχ.continuous.mul ((hΦ m).comp hf)).norm.pow 2).continuousOn
  have hUi (m:ι):Integrable (fun y=>‖Φ m (f y)•surfaceGradient M χ y‖^2) μ:=
    hi _ (((((hΦ m).comp hf).continuousOn).smul hgrad).norm.pow 2)
  constructor
  · rw [←integral_finsetSum]
    · apply integral_mono (integrable_finsetSum J (fun m _=>hGi m)) (hi _ (hχ.continuous.norm.pow 2).continuousOn)
      intro y
      simp_rw [norm_mul,mul_pow,←Finset.mul_sum,Real.norm_eq_abs,sq_abs]
      change χ y^2*(∑m∈J,(Φ m (f y))^2)≤|χ y|^2
      rw [sq_abs]
      exact mul_le_of_le_one_right (sq_nonneg _) (hList (f y))
    · exact fun m _=>hGi m
  · rw [←integral_finsetSum]
    · apply integral_mono (integrable_finsetSum J (fun m _=>hUi m)) (hi _ (hgrad.norm.pow 2))
      intro y
      simp_rw [norm_smul,mul_pow,←Finset.sum_mul,Real.norm_eq_abs,sq_abs]
      exact mul_le_of_le_one_left (sq_nonneg _) (hList (f y))
    · exact fun m _=>hUi m

end YauGap.Rotation
