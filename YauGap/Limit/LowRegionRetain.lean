module

public import YauGap.Limit.LowRegionZ

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent YauGap.Normal

variable {n:ℕ}{M:Set (E (n+2))}

/-- A fixed positive amplitude tail controls the upper center mass,
without a bound on total normalized area. -/
theorem center_mass_upper (hM:Hypersurface M){κ W:ℝ}(hκ:0≤κ)
    {f:E (n+2)→ℝ}(hf:ContDiff ℝ ∞ f){C:Set (E (n+2))}(hC:MeasurableSet C)
    (hBand:∀x∈C,3/4≤f x):
    let μ:=ENNReal.ofReal κ • surfaceMeasure M
    (∫ x in {x|1/4≤|f x|},|f x|^(3/2:ℝ)∂μ)≤W→μ.real C≤4*W:=by
  intro μ ht
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  letI:IsFiniteMeasure μ:=Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hI:Integrable (fun x=>|f x|^(3/2:ℝ)) μ:=
    (surface_integrable_of_continuousOn hM (hf.continuous.abs.rpow_const
      (fun _=>Or.inr (by norm_num))).continuousOn).smul_measure ENNReal.ofReal_ne_top
  have hSub:C⊆{x:E (n+2)|1/4≤|f x|}:=by
    intro x hx
    exact (show (1/4:ℝ)≤3/4 by norm_num).trans ((hBand x hx).trans (le_abs_self _))
  have hLow:∀x∈C,(1/4:ℝ)≤|f x|^(3/2:ℝ):=by
    intro x hx
    calc
      _=(1/2:ℝ)^2:=by norm_num
      _=(1/2:ℝ)^(2:ℝ):=by norm_num
      _≤(1/2:ℝ)^(3/2:ℝ):=Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _≤_:=Real.rpow_le_rpow (by norm_num) ((show (1/2:ℝ)≤3/4 by norm_num).trans
        ((hBand x hx).trans (le_abs_self _))) (by norm_num)
  have h:=measureReal_le_integral_div μ hC hSub hI.integrableOn
    (fun x=>Real.rpow_nonneg (abs_nonneg (f x)) _) (by norm_num: (0:ℝ)<1/4) hLow
  exact h.trans (by linarith)

/-- The strict high-value deficit selects actual positive measure in
the smaller region Z≤1−δ. Uses only the upper center mass and genuine
pointwise trace range. -/
theorem center_deficit_mass (hM:Hypersurface M){κ b Q:ℝ}(hκ:0≤κ)(hb:0<b)(hQ:0≤Q)
    {C:Set (E (n+2))}(hC:MeasurableSet C)
    {z:E (n+2)→ℝ}(hz:ContDiff ℝ ∞ z)(hRange:∀x∈M,z x∈Icc (0:ℝ) 1):
    let μ:=ENNReal.ofReal κ • surfaceMeasure M
    μ.real C≤Q→3*b/4≤(∫ x in C,1-z x∂μ)→
    let δ:=b/(4*(Q+1))
    b/2≤μ.real (C∩{x|z x≤1-δ}):=by
  intro μ hMASS hDef δ
  have hδ:0<δ:=div_pos hb (by positivity)
  let S:=C∩{x|z x≤1-δ}
  have hS:MeasurableSet S:=hC.inter (measurableSet_le hz.continuous.measurable measurable_const)
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  letI:IsFiniteMeasure μ:=Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hμ:∀ᵐ x∂μ,x∈M:=Measure.ae_smul_measure (ae_restrict_mem hM.1.measurableSet) _
  have hZ:Integrable (fun x=>1-z x) μ:=(integrable_const _).sub
    ((surface_integrable_of_continuousOn hM hz.continuous.continuousOn).smul_measure ENNReal.ofReal_ne_top)
  have hBound:(∫ x in C,1-z x∂μ)≤μ.real S+δ*μ.real C:=by
    rw[←integral_indicator hC]
    rw[←show (∫ x in S,(1:ℝ)∂μ)=μ.real S by simp[integral_const,smul_eq_mul]]
    rw[←show (∫ x in C,δ∂μ)=δ*μ.real C by simp[integral_const,smul_eq_mul,mul_comm]]
    rw[←integral_indicator hS,←integral_indicator hC,←integral_add
      ((integrable_const _).indicator hS) ((integrable_const _).indicator hC)]
    apply integral_mono_ae (hZ.indicator hC)
      (((integrable_const _).indicator hS).add ((integrable_const _).indicator hC))
    filter_upwards[hμ] with x hx
    by_cases hc:x∈C
    · by_cases hs:z x≤1-δ
      · have hm:x∈S:=⟨hc,hs⟩
        simp only[indicator_of_mem hc,Pi.add_apply,indicator_of_mem hm]
        linarith[(hRange x hx).1]
      · have hm:x∉S:=fun h=>hs h.2
        simp only[indicator_of_mem hc,Pi.add_apply,indicator_of_notMem hm,zero_add]
        linarith [lt_of_not_ge hs]
    · have hm:x∉S:=fun h=>hc h.1
      simp [hc,hm]
  have hD:δ*μ.real C≤b/4:=by
    refine (mul_le_mul_of_nonneg_left hMASS hδ.le).trans ?_
    dsimp[δ]
    have hP:0<4*(Q+1):=by positivity
    apply (le_div_iff₀ (by norm_num: (0:ℝ)<4)).2
    field_simp[hP.ne',show Q+1≠0 by positivity]
    nlinarith
  exact by linarith

end YauGap.Limit
