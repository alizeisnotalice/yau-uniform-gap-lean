module
public import YauGap.Rotation.AngularScaleGeometryCompactTraceSchur

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
open Geometry Hodge Sampling

variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem angularScale_compact_value_kernel {x y:V}(hn:2≤n)(hx:‖x‖=1)(hy:‖y‖=1)(hne:x≠y)
    {weight t D:ℝ}{k:ℝ→ℝ}(hD:0≤D)
    (hK:∀l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ))):
    ENNReal.ofReal |wedgeActualGreen weight t k y x|≤
      ENNReal.ofReal D*rootWedgeMetricTruncated (n-1) t x y:=by
  let l:=Real.arccos ⟪x,y⟫_ℝ
  have hl:0<l:=Real.arccos_pos.mpr (wedge_inner_lt_one_of_off hx hy hne)
  unfold wedgeActualGreen
  rw [show ⟪y,x⟫_ℝ=⟪x,y⟫_ℝ from real_inner_comm _ _]
  change ENNReal.ofReal |radialCompactGreen n weight t k l|≤_
  by_cases hlt:l<t
  · refine (ENNReal.ofReal_le_ofReal (hK l ⟨hl,hlt⟩)).trans ?_
    rw [ENNReal.ofReal_mul hD]
    apply mul_le_mul_right
    have h:=root_wedge_order_kernel_le_metric hn hx hy hne t
    change wedgeOrderOneKernel n t l≤_ at h
    rw [wedgeOrderOneKernel,if_pos ⟨hl,hlt⟩] at h
    exact h
  · rw [radialCompactGreen_outer n weight t k (le_of_not_gt hlt),abs_zero,ENNReal.ofReal_zero]
    exact zero_le

theorem angularScale_compact_normal_kernel {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {L:NNReal}(hL:LipschitzOnWith L (outwardSphereNormal M c) M)
    {weight t D E B:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hD:0≤D)(hE:0≤E)(hB:0≤B)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    (hDer:∀s,|deriv Real.smoothTransition s|≤B)
    {x y:V}(hx:x∈M)(hy:y∈M)(hne:x≠y):
    ENNReal.ofReal ‖surfaceKernelNormalLimit M c weight t k x y‖≤
      ENNReal.ofReal (((L:ℝ)+2)*(4*B*D+E))*rootWedgeMetricTruncated (n-1) t x y:=by
  obtain ⟨j,hj⟩:=(surfaceKernelNormalError_eventually_eq hM hc hw ht htπ hI hx hy hne).exists
  rw [←hj]
  have h:=surfaceKernelNormalError_bound hM hn hc hL hw ht htπ hD hE hB hI hK hKd hDer hx hy hne j
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal]
  unfold rootWedgeMetricTruncated
  split_ifs <;> simp

/-- Both genuine scalar compact integral and differentiated normal
integral have a fixed-surface L² estimate by the charge alone. -/
theorem angularScale_compact_value_normal_sq {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {L:NNReal}(hL:LipschitzOnWith L (outwardSphereNormal M c) M)
    {weight t D E B κ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hD:0≤D)(hE:0≤E)(hB:0≤B)(hκ:0≤κ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    (hDer:∀s,|deriv Real.smoothTransition s|≤B)
    (hGrowth:∀x s,0<s→s≤t→surfaceMeasure M (ball x s)≤ENNReal.ofReal (κ*s^n))
    {G:V→ℝ}(hG:ContDiff ℝ 1 G):
    let R:=2*(2:ℝ)^(n-1)*κ*t
    let C:=((L:ℝ)+2)*(4*B*D+E)
    let E₀:=∫⁻ y,ENNReal.ofReal (‖G y‖^2)∂surfaceMeasure M
    (∫⁻ x,ENNReal.ofReal (‖wedgeActualPotential M weight t k G x‖^2)∂surfaceMeasure M)≤ENNReal.ofReal ((D*R)^2)*E₀ ∧
    (∫⁻ x,ENNReal.ofReal (‖∫ y,G y•surfaceKernelNormalLimit M c weight t k x y∂surfaceMeasure M‖^2)∂surfaceMeasure M)≤
      ENNReal.ofReal ((C*R)^2)*E₀:=by
  let μ:=surfaceMeasure M
  letI:IsFiniteMeasure μ:=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let A(y:V):=ENNReal.ofReal |G y|
  have hA:Measurable A:=hG.continuous.abs.measurable.ennreal_ofReal
  have hMems:∀ᵐ x∂μ,x∈M:=ae_restrict_mem hM.1.measurableSet
  have hNe(x:V):∀ᵐ y∂μ,x≠y:=by
    rw [ae_iff]
    simpa [ne_comm] using Absorption.surfaceMeasure_singleton (by omega : 0<n) M x
  have hAeq:(∫⁻y,A y^2∂μ)=∫⁻y,ENNReal.ofReal (‖G y‖^2)∂μ:=by
    apply lintegral_congr
    intro y
    rw [Real.norm_eq_abs,ENNReal.ofReal_pow (abs_nonneg _)]
  dsimp only
  rw [←hAeq]
  constructor
  · apply angularScale_compact_order_operator n hn μ ht hκ hD hGrowth A hA
    filter_upwards [hMems] with x hx
    filter_upwards [hMems,hNe x] with y hy hne
    change ENNReal.ofReal ‖G y*wedgeActualGreen weight t k y x‖≤_
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,ENNReal.ofReal_mul (abs_nonneg _)]
    exact (mul_le_mul_right (angularScale_compact_value_kernel hn (hM.2.2.1 x hx) (hM.2.2.1 y hy) hne hD hK) _).trans_eq (by dsimp [A];ring)
  · apply angularScale_compact_order_operator n hn μ ht hκ (by positivity) hGrowth A hA
    filter_upwards [hMems] with x hx
    filter_upwards [hMems,hNe x] with y hy hne
    change ENNReal.ofReal ‖G y•surfaceKernelNormalLimit M c weight t k x y‖≤_
    rw [norm_smul,Real.norm_eq_abs,ENNReal.ofReal_mul (abs_nonneg _)]
    exact (mul_le_mul_right (angularScale_compact_normal_kernel hM hn hc hL hw ht htπ hD hE hB hI hK hKd hDer hx hy hne) _).trans_eq (by dsimp [A];ring)

end YauGap.Rotation
