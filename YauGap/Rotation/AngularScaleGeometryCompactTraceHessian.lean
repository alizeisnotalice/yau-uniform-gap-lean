module
public import YauGap.Rotation.AngularScaleGeometryCompactTracePieces

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
open Geometry Hodge Sampling

variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Both terms of the actual compact trace derivative are controlled
by the same order-one positive kernel on the fixed smooth surface.
The normal Lipschitz factor is explicitly fixed-M only. -/
theorem angularScale_compact_gradient_sq {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (Separation.wall M) c)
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
    let C:=((3*(n:ℝ)+7)*D+((L:ℝ)+2)*(4*B*D+E))
    (∫⁻ x,ENNReal.ofReal (‖surfaceKernelTraceGradient M c weight t k G x‖^2)∂surfaceMeasure M)≤
      ENNReal.ofReal (2*(C*R)^2)*
        ((∫⁻ y,ENNReal.ofReal (‖G y‖^2)∂surfaceMeasure M)+
         (∫⁻ y,ENNReal.ofReal (‖surfaceGradient M G y‖^2)∂surfaceMeasure M)):=by
  classical
  let μ:=surfaceMeasure M
  letI:IsFiniteMeasure μ:=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let A(y:V):=ENNReal.ofReal (M.piecewise (fun y=>|G y|+‖surfaceGradient M G y‖) 0 y)
  have hA:Measurable A:=((hG.continuous.abs.continuousOn.add (continuousOn_surfaceGradient hM.2.2.2.1 hG).norm).measurable_piecewise
    continuousOn_const hM.1.measurableSet).ennreal_ofReal
  let R:=2*(2:ℝ)^(n-1)*κ*t
  let C₁:ℝ:=(3*(n:ℝ)+7)*D
  let C₂:ℝ:=((L:ℝ)+2)*(4*B*D+E)
  let P(x:V):=∫⁻ y,rootWedgeMetricTruncated (n-1) t x y*A y∂μ
  have hP:Measurable P:=((angularScale_compact_order_measurable n t).mul (hA.comp measurable_snd)).lintegral_prod_right'
  have hMems:∀ᵐ y∂μ,y∈M:=ae_restrict_mem hM.1.measurableSet
  have hNe(x:V):∀ᵐ y∂μ,x≠y:=by
    rw [ae_iff];simpa [ne_comm] using Absorption.surfaceMeasure_singleton (by omega : 0<n) M x
  have hNormal(x:V)(hx:x∈M):ENNReal.ofReal ‖∫ y,G y•surfaceKernelNormalLimit M c weight t k x y∂μ‖≤ENNReal.ofReal C₂*P x:=by
    rw [ofReal_norm,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [hMems,hNe x] with y hy hne
    rw [←ofReal_norm,norm_smul,Real.norm_eq_abs,ENNReal.ofReal_mul (abs_nonneg _)]
    have h:=angularScale_compact_normal_kernel hM hn hc hL hw ht htπ hD hE hB hI hK hKd hDer hx hy hne
    have hA':ENNReal.ofReal |G y|≤A y:=by dsimp [A];rw [piecewise_eq_of_mem _ _ _ hy];exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (norm_nonneg _))
    exact (mul_le_mul' hA' h).trans_eq (by dsimp [C₂];ring)
  have hTang(x:V)(hx:x∈M):ENNReal.ofReal ‖surfaceKernelTangentLimit M weight t k G x‖≤ENNReal.ofReal C₁*P x:=by
    have hr:∀s,0<s→s≤t→((surfaceMeasure M).restrict univ) (ball x s)≤ENNReal.ofReal (κ*s^n):=by
      intro s hs hst
      simpa only [Measure.restrict_univ] using hGrowth x s hs hst
    have h:=surfaceKernelTangentLimit_order_bound hM hn hw ht htπ hD hκ hI hK x
      (hM.2.2.1 x hx) hG MeasurableSet.univ (fun y _ h=>False.elim (h (mem_univ y))) hr
    rw [Measure.restrict_univ] at h
    refine h.trans_eq ?_
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hMems] with y hy
    simp [A,hy]
  have hPt:∀ᵐ x∂μ,ENNReal.ofReal ‖surfaceKernelTraceGradient M c weight t k G x‖≤ENNReal.ofReal (C₁+C₂)*P x:=by
    filter_upwards [hMems] with x hx
    unfold surfaceKernelTraceGradient
    have hNorm:=norm_add_le (-(surfaceTangent M x (surfaceKernelTangentLimit M weight t k G x)))
      (∫y,G y•surfaceKernelNormalLimit M c weight t k x y∂μ)
    rw [norm_neg] at hNorm
    have hT:=hNorm.trans (add_le_add (surfaceTangent_norm_le hM hx _) le_rfl)
    refine (ENNReal.ofReal_le_ofReal hT).trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact (add_le_add (hTang x hx) (hNormal x hx)).trans_eq (by
      rw [←add_mul,←ENNReal.ofReal_add (by dsimp [C₁];positivity) (by dsimp [C₂];positivity)])
  have hEnergy:(∫⁻ y,A y^2∂μ)≤2*((∫⁻ y,ENNReal.ofReal (‖G y‖^2)∂μ)+
      (∫⁻ y,ENNReal.ofReal (‖surfaceGradient M G y‖^2)∂μ)):=by
    calc
      _≤∫⁻ y,2*(ENNReal.ofReal (‖G y‖^2)+ENNReal.ofReal (‖surfaceGradient M G y‖^2))∂μ:=by
        apply lintegral_mono_ae
        filter_upwards [hMems] with y hy
        dsimp [A]
        rw [piecewise_eq_of_mem _ _ _ hy,←ENNReal.ofReal_pow (by positivity)]
        have hR:(|G y|+‖surfaceGradient M G y‖)^2≤2*(‖G y‖^2+‖surfaceGradient M G y‖^2):=by
          rw [Real.norm_eq_abs]
          nlinarith [sq_nonneg (|G y|-‖surfaceGradient M G y‖)]
        exact (ENNReal.ofReal_le_ofReal hR).trans_eq (by
          rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)];norm_num)
      _=_:=by
        rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_left (show Measurable (fun y:V=>ENNReal.ofReal (‖G y‖^2)) from hG.continuous.norm.pow 2 |>.measurable.ennreal_ofReal)]
  have hC:0≤C₁+C₂:=by dsimp [C₁,C₂];positivity
  dsimp only
  calc
    _≤∫⁻ x,ENNReal.ofReal ((C₁+C₂)^2)*P x^2∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [hPt] with x hx
      rw [ENNReal.ofReal_pow (norm_nonneg _),ENNReal.ofReal_pow hC,←mul_pow]
      exact pow_le_pow_left₀ zero_le hx 2
    _=ENNReal.ofReal ((C₁+C₂)^2)*(∫⁻ x,P x^2∂μ):=lintegral_const_mul _ (hP.pow_const 2)
    _≤ENNReal.ofReal ((C₁+C₂)^2)*(ENNReal.ofReal (R^2)*(∫⁻ x,A x^2∂μ)):=
      mul_le_mul_right (angularScale_compact_order_schur n hn μ ht hκ hGrowth A hA) _
    _≤ENNReal.ofReal ((C₁+C₂)^2)*(ENNReal.ofReal (R^2)*(2*((∫⁻ y,ENNReal.ofReal (‖G y‖^2)∂μ)+
      (∫⁻ y,ENNReal.ofReal (‖surfaceGradient M G y‖^2)∂μ)))):=mul_le_mul_right (mul_le_mul_right hEnergy _) _
    _=_:=by
      rw [←mul_assoc,←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _)]
      have hcoef:ENNReal.ofReal ((C₁+C₂)^2*R^2)*2=ENNReal.ofReal (2*((C₁+C₂)*R)^2):=by
        calc
          _=ENNReal.ofReal 2*ENNReal.ofReal ((C₁+C₂)^2*R^2):=by norm_num;ring
          _=_:=by rw [←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)];congr 1;ring
      rw [hcoef]

end YauGap.Rotation
