module
public import YauGap.Rotation.AngularScaleGeometryCompactTraceHessian
public import YauGap.Rotation.AngularScaleGeometryCompactTraceLinear
public import YauGap.Rotation.SurfaceDivergenceContinuity

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
open Geometry Hodge Sampling

variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Fixed-surface H¹ continuity of the genuine compact scalar and
gradient trace operators. The constant depends on the actual smooth
surface and fixed radial kernel, never on the varying charge. -/
theorem angularScale_compactTrace_real_bound {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (Separation.wall M) c)
    {weight t D E:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hD:0≤D)(hE:0≤E)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n):
    ∃ C:ℝ,0≤C∧∀ {G:V→ℝ},ContDiff ℝ 1 G→
      (∫ x,‖wedgeActualPotential M weight t k G x‖^2∂surfaceMeasure M)≤C*(∫ y,‖G y‖^2∂surfaceMeasure M) ∧
      (∫ x,‖surfaceKernelTraceGradient M c weight t k G x‖^2∂surfaceMeasure M)≤
        C*((∫ y,‖G y‖^2∂surfaceMeasure M)+(∫ y,‖surfaceGradient M G y‖^2∂surfaceMeasure M)):=by
  obtain ⟨κ,hκ,hGrowth⟩:=surfaceDivergence_global_growth hM
  obtain ⟨L,hL⟩:=surfaceDivergence_normal_lipschitz hM hc
  obtain ⟨B,hB,hDer⟩:=surfaceDivergence_transition_deriv_bound
  let R:=2*(2:ℝ)^(n-1)*κ*t
  let C₁:ℝ:=2*(((3*(n:ℝ)+7)*D+((L:ℝ)+2)*(4*B*D+E))*R)^2
  let C₀:ℝ:=(D*R)^2
  let C:=C₀+C₁
  refine ⟨C,by dsimp [C,C₀,C₁];positivity,?_⟩
  intro G hG
  let μ:=surfaceMeasure M
  have hRow:∀x∈M,∀s,0<s→s≤t→((surfaceMeasure M).restrict univ) (ball x s)≤ENNReal.ofReal (κ*s^n):=by
    intro x hx s hs hst
    simpa only [Measure.restrict_univ] using hGrowth x s hs
  obtain ⟨hULp,hHLp⟩:=compactTrace_memLp hM hn hc hw ht htπ hD hE hκ hI hK hKd hG
    MeasurableSet.univ (fun y _ h=>False.elim (h (mem_univ y))) hRow
  have hUi:Integrable (fun x=>‖wedgeActualPotential M weight t k G x‖^2) μ:=
    (memLp_two_iff_integrable_sq_norm hULp.aestronglyMeasurable).mp hULp
  have hHi:Integrable (fun x=>‖surfaceKernelTraceGradient M c weight t k G x‖^2) μ:=
    (memLp_two_iff_integrable_sq_norm hHLp.aestronglyMeasurable).mp hHLp
  have hGi:Integrable (fun y=>‖G y‖^2) μ:=surface_integrable_of_continuousOn hM (hG.continuous.norm.pow 2).continuousOn
  have hJI:Integrable (fun y=>‖surfaceGradient M G y‖^2) μ:=surface_integrable_of_continuousOn hM
    ((continuousOn_surfaceGradient hM.2.2.2.1 hG).norm.pow 2)
  have hU: (∫⁻ x,ENNReal.ofReal (‖wedgeActualPotential M weight t k G x‖^2)∂μ)≤
      ENNReal.ofReal C₀*(∫⁻ y,ENNReal.ofReal (‖G y‖^2)∂μ):=
    (angularScale_compact_value_normal_sq hM hn hc hL hw ht htπ hD hE hB hκ hI hK hKd hDer (fun x s hs _=>hGrowth x s hs) hG).1
  have hH: (∫⁻ x,ENNReal.ofReal (‖surfaceKernelTraceGradient M c weight t k G x‖^2)∂μ)≤
      ENNReal.ofReal C₁*((∫⁻ y,ENNReal.ofReal (‖G y‖^2)∂μ)+
        (∫⁻ y,ENNReal.ofReal (‖surfaceGradient M G y‖^2)∂μ)):=
    angularScale_compact_gradient_sq hM hn hc hL hw ht htπ hD hE hB hκ hI hK hKd hDer (fun x s hs _=>hGrowth x s hs) hG
  have hG0:0≤∫y,‖G y‖^2∂μ:=integral_nonneg (fun _=>sq_nonneg _)
  have hJ0:0≤∫y,‖surfaceGradient M G y‖^2∂μ:=integral_nonneg (fun _=>sq_nonneg _)
  rw [←ofReal_integral_eq_lintegral_ofReal hUi (ae_of_all _ (fun _=>sq_nonneg _)),
    ←ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ (fun _=>sq_nonneg _)),
    ←ENNReal.ofReal_mul (show 0≤C₀ by dsimp [C₀];positivity)] at hU
  rw [←ofReal_integral_eq_lintegral_ofReal hHi (ae_of_all _ (fun _=>sq_nonneg _)),
    ←ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ (fun _=>sq_nonneg _)),
    ←ofReal_integral_eq_lintegral_ofReal hJI (ae_of_all _ (fun _=>sq_nonneg _)),
    ←ENNReal.ofReal_add hG0 hJ0,
    ←ENNReal.ofReal_mul (show 0≤C₁ by dsimp [C₁];positivity)] at hH
  exact ⟨((ENNReal.ofReal_le_ofReal_iff (by dsimp[C₀];positivity)).mp hU).trans
    (mul_le_mul_of_nonneg_right (show C₀≤C from le_add_of_nonneg_right (by dsimp [C₁];positivity)) hG0),
    ((ENNReal.ofReal_le_ofReal_iff (by dsimp[C₁];positivity)).mp hH).trans
    (mul_le_mul_of_nonneg_right (show C₁≤C from le_add_of_nonneg_left (by dsimp [C₀];positivity)) (add_nonneg hG0 hJ0))⟩

/-- Strong H¹ convergence of true smooth charges implies strong L²
convergence of the actual compact scalar and differentiated trace,
through pointwise difference linearity on the same fixed M. -/
theorem angularScale_compactTrace_strong {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (Separation.wall M) c)
    {weight t D E:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hD:0≤D)(hE:0≤E)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    (G:ℕ→V→ℝ)(g:V→ℝ)(hG:∀j,ContDiff ℝ 1 (G j))(hg:ContDiff ℝ 1 g)
    (hVal:Tendsto (fun j=>∫y,‖G j y-g y‖^2∂surfaceMeasure M) atTop (𝓝 0))
    (hGrad:Tendsto (fun j=>∫y,‖surfaceGradient M (G j) y-surfaceGradient M g y‖^2∂surfaceMeasure M) atTop (𝓝 0)):
    Tendsto (fun j=>∫x,‖wedgeActualPotential M weight t k (G j) x-wedgeActualPotential M weight t k g x‖^2∂surfaceMeasure M)
      atTop (𝓝 0) ∧
    Tendsto (fun j=>∫x,‖surfaceKernelTraceGradient M c weight t k (G j) x-surfaceKernelTraceGradient M c weight t k g x‖^2∂surfaceMeasure M)
      atTop (𝓝 0):=by
  obtain ⟨C,hC,hEst⟩:=angularScale_compactTrace_real_bound hM hn hc hw ht htπ hD hE hI hK hKd
  obtain ⟨κ,hκ,hGrowth⟩:=surfaceDivergence_global_growth hM
  have hLinear(j:ℕ)(x:V)(hx:x∈M):=angularScale_compact_linear_sub hM hn hc hw ht htπ hD hE hκ hI hK hKd (fun x s hs _=>hGrowth x s hs) (hG j) hg hx
  have h0(j:ℕ):
      (∫x,‖wedgeActualPotential M weight t k (G j) x-wedgeActualPotential M weight t k g x‖^2∂surfaceMeasure M)≤
      C*(∫y,‖G j y-g y‖^2∂surfaceMeasure M):=by
    refine le_of_eq ?_ |>.trans ((hEst ((hG j).sub hg)).1)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with x hx
    rw [(hLinear j x hx).1]
  have h1(j:ℕ):
      (∫x,‖surfaceKernelTraceGradient M c weight t k (G j) x-surfaceKernelTraceGradient M c weight t k g x‖^2∂surfaceMeasure M)≤
      C*((∫y,‖G j y-g y‖^2∂surfaceMeasure M)+(∫y,‖surfaceGradient M (G j) y-surfaceGradient M g y‖^2∂surfaceMeasure M)):=by
    have hE:=((hEst ((hG j).sub hg)).2)
    have hD:(∫y,‖surfaceGradient M (fun z=>G j z-g z) y‖^2∂surfaceMeasure M)=
        ∫y,‖surfaceGradient M (G j) y-surfaceGradient M g y‖^2∂surfaceMeasure M:=by
      apply integral_congr_ae
      exact ae_of_all _ (fun y=>by
        change ‖surfaceGradient M (fun z=>G j z-g z) y‖^2=‖surfaceGradient M (G j) y-surfaceGradient M g y‖^2
        rw [angularScale_surfaceGradient_sub M ((hG j).differentiable_one y) (hg.differentiable_one y)])
    rw [hD] at hE
    refine le_of_eq ?_ |>.trans hE
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with x hx
    rw [(hLinear j x hx).2]
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [mul_zero] using hVal.const_mul C)
    · exact Eventually.of_forall (fun j=>integral_nonneg (fun _=>sq_nonneg _))
    · exact Eventually.of_forall h0
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [zero_add,mul_zero] using (hVal.add hGrad).const_mul C)
    · exact Eventually.of_forall (fun j=>integral_nonneg (fun _=>sq_nonneg _))
    · exact Eventually.of_forall h1

end YauGap.Rotation
