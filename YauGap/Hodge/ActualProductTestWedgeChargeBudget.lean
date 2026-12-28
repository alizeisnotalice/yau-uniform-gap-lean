module
public import YauGap.Hodge.ActualProductTestWedgeChargeSource
public import YauGap.Rotation.IncrementGroupedActualProfile

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit YauGap.Normalization
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators NNReal Classical
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- True product energy, including the literal intrinsic derivative of
the Lipschitz cutoff. This makes the Schur source energy independent
of any choice of globally smooth representative. -/
theorem actualProduct_charge_energy_fixed {M:Set V}(hM:Hypersurface M){c:Round n→Bool}(hc:GlobalSides (wall M) c)
    {χ f:V→ℝ}{K:ℝ≥0}(hχ:LipschitzOnWith K χ (unitSphere n))(hχm:Measurable χ)
    (hχrange:∀x,0≤χ x∧χ x≤1)(hf:ContDiff ℝ ∞ f){φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ)
    (hVal:∀u,|φ u|≤1){D:ℝ}(hD:0≤D)(hDeriv:∀u,|deriv φ u|≤D)(a:ℝ≥0∞)(ha:a≠⊤):
    let μ:=a•surfaceMeasure M
    let g:=fun x=>χ x*φ (f x)
    let d:=intrinsicTraceGradient M g
    let X:=fun x=>φ (f x)•intrinsicTraceGradient M χ x
    let Y:=fun x=>(χ x*deriv φ (f x))•surfaceGradient M f x
    Integrable (fun x=>(|g x|+‖d x‖)^2) μ∧
    (∫x,(|g x|+‖d x‖)^2∂μ)≤2*(∫x,(g x)^2∂μ)+4*(∫x,‖X x‖^2∂μ)+4*(∫x,‖Y x‖^2∂μ):=by
  intro μ g d X Y
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  letI:IsFiniteMeasure μ:=⟨by change a*surfaceMeasure M univ<⊤;exact ENNReal.mul_lt_top ha.lt_top (measure_lt_top _ _)⟩
  have hg:Measurable g:=hχm.mul (hφ.continuous.measurable.comp hf.continuous.measurable)
  have hgB(x:V):|g x|≤1:=by
    dsimp[g]
    rw[abs_mul,abs_of_nonneg (hχrange x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hχrange x).2).trans (hVal _)
  have hG:Integrable (fun x=>(g x)^2) μ:=(integrable_const (1:ℝ)).mono' (hg.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x=>by rw[Real.norm_of_nonneg (sq_nonneg _),←sq_abs];exact pow_le_one₀ (abs_nonneg _) (hgB x))
  have hX:Integrable (fun x=>‖X x‖^2) μ:=by
    have hm:=((actualProduct_sphereLip_trace_memLp hM hc hχ).smul_measure ha).integrable_norm_pow (by decide)
    apply hm.mono' (((hφ.continuous.measurable.comp hf.continuous.measurable).smul (intrinsicTraceGradient_measurable hM χ)).norm.pow_const 2).aestronglyMeasurable
    exact ae_of_all _ fun x=>by
      change ‖‖X x‖^2‖≤‖intrinsicTraceGradient M χ x‖^2
      rw[Real.norm_of_nonneg (sq_nonneg _),show X x=φ (f x)•intrinsicTraceGradient M χ x from rfl,norm_smul,Real.norm_eq_abs,mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (hVal _))
  have hY:Integrable (fun x=>‖Y x‖^2) μ:=by
    have hF:=((memLp_surfaceGradient hM (hf.of_le (by simp))).smul_measure ha)
    have hm:=hF.integrable_norm_pow (by decide)
    have hMeas:AEStronglyMeasurable Y μ:= (hχm.mul ((measurable_deriv φ).comp hf.continuous.measurable)).aestronglyMeasurable.smul hF.aestronglyMeasurable
    have hMeas':AEStronglyMeasurable (fun x=>‖Y x‖^2) μ := (hMeas.norm.aemeasurable.pow_const 2).aestronglyMeasurable
    apply (hm.const_mul (D^2)).mono' hMeas' 
    exact ae_of_all _ fun x=>by
      change ‖‖Y x‖^2‖≤D^2*‖surfaceGradient M f x‖^2
      rw[Real.norm_of_nonneg (sq_nonneg _),show Y x=(χ x*deriv φ (f x))•surfaceGradient M f x from rfl,
        norm_smul,Real.norm_eq_abs,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply pow_le_pow_left₀ (abs_nonneg _) _ 2
      rw[abs_mul,abs_of_nonneg (hχrange x).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχrange x).2 |>.trans (hDeriv _)
  have hChain:∀ᵐ x∂μ,d x=X x+Y x:=Measure.ae_smul_measure
    ((actualSampling_surface_profile_gradient hM hc hχ hf hφ).mono fun x hx=>by simpa only[d,g,X,Y,add_comm] using hx) _
  let major(x:V):ℝ:=2*(g x)^2+4*‖X x‖^2+4*‖Y x‖^2
  have hMajor:Integrable major μ:=((hG.const_mul 2).add (hX.const_mul 4)).add (hY.const_mul 4)
  have hPt:∀ᵐ x∂μ,(|g x|+‖d x‖)^2≤major x:=by
    filter_upwards[hChain] with x hx
    have hnorm:‖d x‖≤‖X x‖+‖Y x‖:=by rw[hx];exact norm_add_le _ _
    have hSq:‖d x‖^2≤2*‖X x‖^2+2*‖Y x‖^2:=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (by nlinarith [sq_nonneg (‖X x‖-‖Y x‖)])
    dsimp[major]
    nlinarith [sq_nonneg (|g x|-‖d x‖),sq_abs (g x)]
  have hInt:Integrable (fun x=>(|g x|+‖d x‖)^2) μ:=hMajor.mono'
    (by simpa only[Real.norm_eq_abs,Pi.add_apply,d] using ((hg.norm.add (intrinsicTraceGradient_measurable hM g).norm).pow_const 2).aestronglyMeasurable)
    (hPt.mono fun x hx=>by rw[Real.norm_of_nonneg (sq_nonneg _)];exact hx)
  refine ⟨hInt,(integral_mono_ae hInt hMajor hPt).trans_eq ?_⟩
  let f₁:V→ℝ:=fun x=>2*(g x)^2
  let f₂:V→ℝ:=fun x=>4*‖X x‖^2
  let f₃:V→ℝ:=fun x=>4*‖Y x‖^2
  change (∫x,(f₁+f₂+f₃) x∂μ)=_
  have h₁:Integrable f₁ μ:=hG.const_mul 2
  have h₂:Integrable f₂ μ:=hX.const_mul 4
  have h₃:Integrable f₃ μ:=hY.const_mul 4
  rw[integral_add' (h₁.add h₂) h₃,integral_add' h₁ h₂]
  simp only[f₁,f₂,f₃,integral_const_mul]

end YauGap.Hodge
