module

public import YauGap.Limit.LowRegionMeasure

@[expose] public noncomputable section

open scoped ENNReal Topology BigOperators ContDiff InnerProductSpace Classical
open Filter MeasureTheory Metric Set Function
namespace YauGap.Limit
open YauGap.Normal Resolvent Harmonic

variable {n:ℕ}{M:Set (E (n+2))}

/-- The genuine high-parameter resolvent integral over a positive
center band is eventually small. Here the chosen fixed α=1024 is
more than sufficient and the reflection error uses the actual scaled
area L² norm. All constants are independent of the surface. -/
theorem fullP_high_centerIntegral_le (hM:Hypersurface M)
    {s κ α q:ℝ}(hs:0<s)(hκ:0≤κ)(hα:1024≤α)(hq:0<q)
    {f:E (n+2)→ℝ}(hf:ContDiff ℝ ∞ f){C:Set (E (n+2))}(hC:MeasurableSet C)
    (hMass:q≤(ENNReal.ofReal κ • surfaceMeasure M).real C)
    (hBand:∀x∈C,f x≤9/4)
    (hReflect:κ*‖reflection hM s (surfaceL2 hM f hf.continuous)‖^2≤q/16384):
    (∫ x in C,fullP hM (α*s) (surfaceL2 hM f hf.continuous) x∂(ENNReal.ofReal κ • surfaceMeasure M))
      ≤(ENNReal.ofReal κ • surfaceMeasure M).real C/64:=by
  let μ:=ENNReal.ofReal κ • surfaceMeasure M
  let x:=surfaceL2 hM f hf.continuous
  let v:=surfaceIndicator hM C hC
  let I:=fullP hM (α*s) x
  let e:=I-(1+α)⁻¹ • x
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  letI:IsFiniteMeasure μ:=⟨by
    change ENNReal.ofReal κ*surfaceMeasure M univ<⊤
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hα₁:1≤α:=by linarith
  have hp:0<1+α:=by linarith
  have hE:κ*‖e‖^2≤q/16384:=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (fullP_reflection_error_le hM hs hα₁ x) 2) hκ).trans hReflect
  have hμC:μ.real C=κ*‖v‖^2:=by
    rw[surfaceIndicator_norm_sq]
    unfold μ Measure.real
    rw[Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hκ]
  have hYoung:κ*⟪e,v⟫_ℝ≤μ.real C/128:=by
    have hCS:=real_inner_le_norm e v
    have hY:‖e‖*‖v‖≤64*‖e‖^2+‖v‖^2/256:=by nlinarith[sq_nonneg (8*‖e‖-‖v‖/16)]
    have hZ:=mul_le_mul_of_nonneg_left (hCS.trans hY) hκ
    have hMC:q≤μ.real C:=hMass
    rw[hμC] at hMC ⊢
    nlinarith only[hZ,mul_le_mul_of_nonneg_left hE (by norm_num:0≤(64:ℝ)),hMC]
  have hFInt:Integrable f μ:=
    (surface_integrable_of_continuousOn hM hf.continuous.continuousOn).smul_measure ENNReal.ofReal_ne_top
  have hFI:(∫ p in C,f p∂μ)≤(9/4)*μ.real C:=by
    have H:=setIntegral_mono_on hFInt.integrableOn (integrable_const (9/4:ℝ)) hC hBand
    simpa only[integral_const,smul_eq_mul,mul_comm,measureReal_restrict_apply_univ] using H
  have hxx:κ*⟪x,v⟫_ℝ=∫ p in C,f p∂μ:=by
    rw[surfaceIndicator_inner hM hC,mul_surface_setIntegral_eq_scaled hM κ hκ]
    have hAE:∀ᵐ p∂μ,x p=f p:=Measure.ae_smul_measure (surfaceL2_ae hM f hf.continuous) _
    exact setIntegral_congr_ae hC (hAE.mono (fun _ h _=>h))
  have hIx:κ*⟪I,v⟫_ℝ=∫ p in C,I p∂μ:=by
    rw[surfaceIndicator_inner hM hC,mul_surface_setIntegral_eq_scaled hM κ hκ]
  have hSmall:(1+α)⁻¹*(κ*⟪x,v⟫_ℝ)≤μ.real C/256:=by
    rw[hxx]
    calc
      _≤(1+α)⁻¹*((9/4)*μ.real C):=mul_le_mul_of_nonneg_left hFI (inv_nonneg.mpr hp.le)
      _≤_:=by
        have hA: (1+α)⁻¹*(9/4)≤1/256:=by
          apply (inv_mul_le_iff₀ hp).2
          linarith
        nlinarith[mul_le_mul_of_nonneg_right hA (measureReal_nonneg (μ:=μ) (s:=C))]
  rw[←hIx]
  have hInner:κ*⟪I,v⟫_ℝ=κ*⟪e,v⟫_ℝ+(1+α)⁻¹*(κ*⟪x,v⟫_ℝ):=by
    dsimp[e]
    rw[inner_sub_left,real_inner_smul_left]
    ring
  rw[hInner]
  linarith[measureReal_nonneg (μ:=μ) (s:=C)]

/-- For low set L={f<1/32}, a bounded 3/2 tail only on the negative
large-value region suffices. The actual Markov density v=P1_C lies
in [0,1]. Truncation at an arbitrary J proves a genuine quantitative
lower bound without imposing a bound on the total renormalized area. -/
theorem fullP_lowIntegral_lower (hM:Hypersurface M)
    {s κ J:ℝ}(hs:0<s)(hκ:0≤κ)(hJ:0<J)
    {f:E (n+2)→ℝ}(hf:ContDiff ℝ ∞ f){C:Set (E (n+2))}(hC:MeasurableSet C):
    let μ:=ENNReal.ofReal κ • surfaceMeasure M
    let L:={x:E (n+2)|f x<1/32}
    let v:=fullP hM s (surfaceIndicator hM C hC)
    let b:=∫ x in L,v x∂μ
    (μ.real C)/32-(J+1/32)*b-
      (1/Real.sqrt J)*(∫ x in {x:E (n+2)|J < |f x|},|f x|^(3/2:ℝ)∂μ)
      ≤∫ x in C,fullP hM s (surfaceL2 hM f hf.continuous) x∂μ:=by
  let μ:=ENNReal.ofReal κ • surfaceMeasure M
  let L:={x:E (n+2)|f x<1/32}
  let v:=fullP hM s (surfaceIndicator hM C hC)
  let B:={x:E (n+2)| J < |f x|}
  have hL:MeasurableSet L:=measurableSet_lt hf.continuous.measurable measurable_const
  have hB:MeasurableSet B:=measurableSet_lt measurable_const hf.continuous.abs.measurable
  have hV:∀ᵐ x∂μ,v x∈Icc (0:ℝ) 1:=Measure.ae_smul_measure (fullP_indicator_range hM hs hC) _
  have hAef:∀ᵐ x∂μ,surfaceL2 hM f hf.continuous x=f x:=Measure.ae_smul_measure
    (surfaceL2_ae hM f hf.continuous) _
  have hI:(∫ x in C,fullP hM s (surfaceL2 hM f hf.continuous) x∂μ)=∫ x,f x*v x∂μ:=by
    rw[actual_fullP_indicator_symmetry hM hs hκ hC]
    apply integral_congr_ae
    filter_upwards[hAef] with x hx
    change surfaceL2 hM f hf.continuous x*v x=f x*v x
    rw[hx]
  have hVInt:Integrable v μ:=by
    letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
    exact ((Lp.memLp v).integrable (by norm_num: (1:ℝ≥0∞)≤2)).smul_measure ENNReal.ofReal_ne_top
  have hInt:Integrable (fun x=>f x*v x) μ:=by
    refine ((L2.integrable_inner (𝕜:=ℝ) (surfaceL2 hM f hf.continuous) v).smul_measure
      ENNReal.ofReal_ne_top).congr ?_
    filter_upwards[hAef] with x hx
    rw[Real.inner_apply,hx]
  have hTInt:Integrable (fun x=>|f x|^(3/2:ℝ)) μ:=
    (surface_integrable_of_continuousOn hM (hf.continuous.abs.rpow_const
      (fun _=>Or.inr (by norm_num))).continuousOn).smul_measure ENNReal.ofReal_ne_top
  have hPt:∀ᵐ x∂μ,(1/32:ℝ)*v x-(J+1/32)*L.indicator v x-
      (1/Real.sqrt J)*B.indicator (fun x=>|f x|^(3/2:ℝ)) x≤f x*v x:=by
    filter_upwards[hV] with x hx
    have hTail0:0≤B.indicator (fun x=>|f x|^(3/2:ℝ)) x:=
      indicator_nonneg (fun _ _=>Real.rpow_nonneg (abs_nonneg _) _) _
    have hTailNS:0≤(1/Real.sqrt J)*B.indicator (fun x=>|f x|^(3/2:ℝ)) x:=
      mul_nonneg (by positivity) hTail0
    by_cases hLow:x∈L
    · rw[indicator_of_mem hLow]
      by_cases hCut:-J≤f x
      · nlinarith[mul_le_mul_of_nonneg_right hCut hx.1]
      · have hAbs:J < |f x|:=by rw[abs_of_neg (by linarith)];linarith
        rw[indicator_of_mem hAbs]
        have hS:0<Real.sqrt J:=Real.sqrt_pos.mpr hJ
        have hA:0 ≤ |f x|:=abs_nonneg _
        have hR:|f x| ≤ (1/Real.sqrt J)*|f x|^(3/2:ℝ):=by
          rw[show (3/2:ℝ)=1+1/2 by ring,Real.rpow_add (hJ.trans hAbs),Real.rpow_one,←Real.sqrt_eq_rpow]
          rw[one_div,mul_comm (Real.sqrt J)⁻¹,←div_eq_mul_inv]
          exact (le_div_iff₀ hS).2
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hAbs.le) hA)
        have hF: -(1/Real.sqrt J)*|f x|^(3/2:ℝ)≤f x*v x:=by
          have hfx:f x<0:=by linarith
          rw[abs_of_neg hfx] at hR ⊢
          nlinarith[mul_le_mul_of_nonpos_left hx.2 hfx.le]
        have hJv:=mul_nonneg hJ.le hx.1
        nlinarith
    · rw[indicator_of_notMem hLow,mul_zero,sub_zero]
      have hxF:(1/32:ℝ)≤f x:=le_of_not_gt hLow
      nlinarith[mul_le_mul_of_nonneg_right hxF hx.1]
  have hA:=((hVInt.const_mul (1/32:ℝ)).sub ((hVInt.indicator hL).const_mul (J+1/32))
    ).sub ((hTInt.indicator hB).const_mul (1/Real.sqrt J))
  have hIneq:=integral_mono_ae hA hInt hPt
  let v₁:E (n+2)→ℝ:=fun x=>(1/32:ℝ)*v x
  let v₂:E (n+2)→ℝ:=fun x=>(J+1/32)*L.indicator v x
  let v₃:E (n+2)→ℝ:=fun x=>(1/Real.sqrt J)*B.indicator (fun x=>|f x|^(3/2:ℝ)) x
  have h1:Integrable v₁ μ:=hVInt.const_mul _
  have h2:Integrable v₂ μ:=(hVInt.indicator hL).const_mul _
  have h3:Integrable v₃ μ:=(hTInt.indicator hB).const_mul _
  change (∫ x,((v₁-v₂)-v₃) x∂μ)≤_ at hIneq
  simp only[Pi.sub_apply] at hIneq
  have hEq1:(∫ x,v₁ x-v₂ x-v₃ x∂μ)=(∫ x,v₁ x-v₂ x∂μ)-(∫ x,v₃ x∂μ):=integral_sub (h1.sub h2) h3
  have hEq2:(∫ x,v₁ x-v₂ x∂μ)=(∫ x,v₁ x∂μ)-(∫ x,v₂ x∂μ):=integral_sub h1 h2
  rw[hEq1,hEq2] at hIneq
  dsimp only[v₁,v₂,v₃] at hIneq
  rw[integral_const_mul,integral_const_mul,integral_const_mul,
    integral_indicator hL,integral_indicator hB,actual_fullP_indicator_mass hM hs hκ hC] at hIneq
  change μ.real C/32-(J+1/32)*(∫ x in L,v x∂μ)-
    (1/Real.sqrt J)*(∫ x in B,|f x|^(3/2:ℝ)∂μ)≤_
  rw[hI]
  linarith only[hIneq]

end YauGap.Limit
