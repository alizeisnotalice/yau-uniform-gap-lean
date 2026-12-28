module

public import YauGap.Limit.ChamberMaximum
public import YauGap.Limit.LowRegionCentralMass
public import YauGap.Normal.FullSmooth

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent YauGap.Normal

variable {n:ℕ}{M:Set (E (n+2))}{c:Round n→Bool}

/-- A true continuous trace inequality follows from area-a.e. comparison
because every relative open neighborhood of a hypersurface point has
strictly positive induced area. -/
theorem continuous_trace_le_of_ae (hM:Hypersurface M)
    {f g:E (n+2)→ℝ}(hf:Continuous f)(hg:Continuous g)
    (hAE:∀ᵐ x∂surfaceMeasure M,f x≤g x):∀x∈M,f x≤g x:=by
  intro x hx
  by_contra hn
  let U:={y:E (n+2)|g y<f y}
  have hU:IsOpen U:=isOpen_lt hg hf
  have hp:=surfaceMeasure_pos_of_mem_open hM.2.2.2.1 hU hx (show x∈U from lt_of_not_ge hn)
  have hz:surfaceMeasure M U=0:=by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards[hAE] with y hy
    exact not_lt_of_ge hy
  exact (ne_of_gt hp) hz

/-- Markov positivity and preservation of constants on the actual smooth
resolvent trace, extended pointwise to the entire sphere by the actual
chamber maximum principle. -/
theorem exists_actual_resolvent_range (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    (hn:0<n){s:ℝ}(hs:0<s){g:E (n+2)→ℝ}(hg:ContDiff ℝ ∞ g)
    (hRange:∀x∈M,g x∈Icc (0:ℝ) 1):
    ∃(z:E (n+2)→ℝ)(hz:ContDiff ℝ ∞ z),
      surfaceL2 hM z hz.continuous=fullP hM s (surfaceL2 hM g hg.continuous) ∧
      ∃A:ActualChamberExtension hM hc z hz,∀x∈unitSphere n,A.value x∈Icc (0:ℝ) 1:=by
  obtain ⟨z,hz,hP⟩:=fullP_smooth hM hn hs hg
  let f:=surfaceL2 hM g hg.continuous
  have hF0:∀ᵐ x∂surfaceMeasure M,0≤f x:=by
    filter_upwards[surfaceL2_ae hM g hg.continuous,
      ae_restrict_mem (μ:=μHE[n]) hM.1.measurableSet] with x hx hm
    exact hx.symm ▸ (hRange x hm).1
  have hF1:∀ᵐ x∂surfaceMeasure M,f x≤surfaceOneL2 hM x:=by
    filter_upwards[surfaceL2_ae hM g hg.continuous,
      surfaceL2_ae hM (fun _=>1) continuous_const,
      ae_restrict_mem (μ:=μHE[n]) hM.1.measurableSet] with x hx h1 hm
    exact hx.symm ▸ (h1.symm ▸ (hRange x hm).2)
  have hlo:=fullP_nonneg hM hs hF0
  have hhi:=fullP_mono hM hs hF1
  have hOne:fullP hM s (surfaceOneL2 hM)=surfaceOneL2 hM:=by
    simpa only[one_smul] using fullP_constant hM s 1
  rw[hOne,←hP] at hhi
  rw[←hP] at hlo
  have hz0:∀ᵐ x∂surfaceMeasure M,0≤z x:=by
    filter_upwards[hlo,surfaceL2_ae hM z hz.continuous] with x hx he
    rwa[←he]
  have hz1:∀ᵐ x∂surfaceMeasure M,z x≤1:=by
    filter_upwards[hhi,surfaceL2_ae hM z hz.continuous,
      surfaceL2_ae hM (fun _=>1) continuous_const] with x hx he h1
    exact he ▸ (h1 ▸ hx)
  have hZ (x:E (n+2))(hx:x∈M):z x∈Icc (0:ℝ) 1:=
    ⟨continuous_trace_le_of_ae hM continuous_const hz.continuous hz0 x hx,
      continuous_trace_le_of_ae hM hz.continuous continuous_const hz1 x hx⟩
  obtain ⟨A⟩:=exists_actualChamberExtension hM hc hz
  exact ⟨z,hz,hP,A,A.range_of_trace_range hZ⟩

/-- Weighted center deficit from the genuine normal Markov resolvent.
The hypotheses on g are only its smooth trace range and small nonzero
support mass on the low set; no bound on the total area is invoked. -/
theorem resolvent_center_deficit (hM:Hypersurface M)
    {s κ b:ℝ}(hs:0<s)(hκ:0≤κ)(hb:0<b)
    {C L:Set (E (n+2))}(hC:MeasurableSet C)(hL:MeasurableSet L)
    {g z:E (n+2)→ℝ}(hg:ContDiff ℝ ∞ g)(hz:ContDiff ℝ ∞ z)
    (hP:surfaceL2 hM z hz.continuous=fullP hM s (surfaceL2 hM g hg.continuous))
    (hRange:∀x∈M,g x∈Icc (0:ℝ) 1):
    let μ:=ENNReal.ofReal κ • surfaceMeasure M
    b≤(∫ x in C,fullP hM s (surfaceIndicator hM L hL) x∂μ) →
    μ.real (L∩{x|0<g x})≤b/4 →
    3*b/4≤∫ x in C,1-z x∂μ:=by
  intro μ hMix hSmall
  let p:=fullP hM s (surfaceIndicator hM C hC)
  have hμ:∀ᵐ x∂μ,x∈M:=Measure.ae_smul_measure
    (ae_restrict_mem hM.1.measurableSet) _
  have hPr:∀ᵐ x∂μ,p x∈Icc (0:ℝ) 1:=
    Measure.ae_smul_measure (fullP_indicator_range hM hs hC) _
  have hInt:Integrable (fun x=>p x) μ:=by
    letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
    exact ((Lp.memLp p).integrable (by norm_num: (1:ℝ≥0∞)≤2)).smul_measure ENNReal.ofReal_ne_top
  have hGP:Integrable (fun x=>g x*p x) μ:=by
    apply hInt.bdd_mul hg.continuous.measurable.aestronglyMeasurable
    filter_upwards[hμ] with x hx
    rw[Real.norm_eq_abs,abs_of_nonneg (hRange x hx).1]
    exact (hRange x hx).2
  have hD:Integrable (fun x=>(1-g x)*p x) μ:=by
    apply hInt.bdd_mul (continuous_const.sub hg.continuous).measurable.aestronglyMeasurable
    filter_upwards[hμ] with x hx
    change ‖1-g x‖≤(1:ℝ)
    rw[Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hRange x hx).2)]
    linarith[(hRange x hx).1]
  have hMass:=actual_fullP_indicator_mass hM hs hκ hC
  have hSym:=actual_fullP_indicator_symmetry hM hs hκ hC (surfaceL2 hM g hg.continuous)
  rw[←hP] at hSym
  have hZint:(∫ x in C,z x∂μ)=∫ x,g x*p x∂μ:=by
    refine (setIntegral_congr_ae hC ?_).trans (hSym.trans (integral_congr_ae ?_))
    · exact (Measure.ae_smul_measure (surfaceL2_ae hM z hz.continuous) _).mono (fun _ he _=>he.symm)
    · filter_upwards[Measure.ae_smul_measure (surfaceL2_ae hM g hg.continuous) (ENNReal.ofReal κ)] with x hx
      exact congrArg (fun t=>t*p x) hx
  have hC1:(∫ x in C,(1:ℝ)∂μ)=μ.real C:=by simp[integral_const,smul_eq_mul]
  have hZ:Integrable z μ:=(surface_integrable_of_continuousOn hM hz.continuous.continuousOn).smul_measure ENNReal.ofReal_ne_top
  have hEq:(∫ x in C,1-z x∂μ)=∫ x,(1-g x)*p x∂μ:=by
    letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
    letI:IsFiniteMeasure μ:=Measure.smul_finite _ ENNReal.ofReal_ne_top
    rw[show (∫ x in C,1-z x∂μ)=(∫ x in C,(1:ℝ)∂μ)-(∫ x in C,z x∂μ) from
      integral_sub (integrable_const _) hZ.integrableOn,hC1,hZint,←hMass]
    exact (show (∫ x,(1-g x)*p x∂μ)=_ by
      simp_rw[sub_mul,one_mul]
      exact integral_sub hInt hGP).symm
  have hNN:∀ᵐ x∂μ,0≤(1-g x)*p x:=by
    filter_upwards[hμ,hPr] with x hx hp
    exact mul_nonneg (sub_nonneg.mpr (hRange x hx).2) hp.1
  have hLower:(∫ x in L,(1-g x)*p x∂μ)≤∫ x,(1-g x)*p x∂μ:=by
    calc
      _≤∫ x in univ,(1-g x)*p x∂μ:=setIntegral_mono_set hD.integrableOn
        (ae_restrict_of_ae hNN) (Eventually.of_forall fun _ _=>mem_univ _)
      _=_:=setIntegral_univ
  have hBound:(∫ x in L,g x*p x∂μ)≤μ.real (L∩{x|0<g x}):=by
    letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
    letI:IsFiniteMeasure μ:=Measure.smul_finite _ ENNReal.ofReal_ne_top
    have hS:MeasurableSet (L∩{x|0<g x}):=hL.inter (measurableSet_lt measurable_const hg.continuous.measurable)
    rw[←integral_indicator hL,←show (∫ x in L∩{x|0<g x},(1:ℝ)∂μ)=μ.real (L∩{x|0<g x}) by simp,
      ←integral_indicator hS]
    apply integral_mono_ae (hGP.indicator hL) ((integrable_const _).indicator hS)
    filter_upwards[hμ,hPr] with x hx hp
    by_cases hl:x∈L
    · by_cases hg':0<g x
      · simp only[indicator_of_mem hl,indicator_of_mem (show x∈L∩{x|0<g x} from ⟨hl,hg'⟩)]
        exact mul_le_one₀ (hRange x hx).2 hp.1 hp.2
      · have hg0:g x=0:=le_antisymm (le_of_not_gt hg') (hRange x hx).1
        simp[hl,hg0,hg']
    · simp[hl]
  rw[actual_fullP_indicator_cross hM hs hκ hC hL] at hMix
  have hSplit:(∫ x in L,(1-g x)*p x∂μ)=(∫ x in L,p x∂μ)-(∫ x in L,g x*p x∂μ):=by
    simp_rw[sub_mul,one_mul]
    exact integral_sub hInt.integrableOn hGP.integrableOn
  rw[hEq]
  linarith

end YauGap.Limit
