module

public import YauGap.Limit.LowRegionResolvent

@[expose] public noncomputable section

open scoped ENNReal Topology BigOperators ContDiff InnerProductSpace Classical
open Filter MeasureTheory Metric Set Function
namespace YauGap.Limit
open YauGap.Normal Resolvent Harmonic

variable {n:ℕ}{M:Set (E (n+2))}

/-- Actual L² indicator on the finite induced surface area. -/
def surfaceIndicator (hM:Hypersurface M)(S:Set (E (n+2)))(hS:MeasurableSet S):ScalarL2 M:=by
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  exact indicatorConstLp 2 hS.nullMeasurableSet (measure_ne_top _ _) (1:ℝ)

theorem surfaceIndicator_ae (hM:Hypersurface M){S:Set (E (n+2))}(hS:MeasurableSet S):
    surfaceIndicator hM S hS=ᵐ[surfaceMeasure M] S.indicator (fun _=>(1:ℝ)):=
  indicatorConstLp_coeFn

theorem surfaceIndicator_norm_sq (hM:Hypersurface M){S:Set (E (n+2))}(hS:MeasurableSet S):
    ‖surfaceIndicator hM S hS‖^2=(surfaceMeasure M).real S:=by
  unfold surfaceIndicator
  rw[norm_indicatorConstLp (by norm_num) (by simp),norm_one,one_mul]
  norm_num only[ENNReal.toReal_ofNat]
  rw[←Real.sqrt_eq_rpow,Real.sq_sqrt measureReal_nonneg]

theorem surfaceIndicator_inner (hM:Hypersurface M){S:Set (E (n+2))}(hS:MeasurableSet S)
    (x:ScalarL2 M):
    ⟪x,surfaceIndicator hM S hS⟫_ℝ=∫ q in S,x q∂surfaceMeasure M:=by
  unfold surfaceIndicator
  rw[real_inner_comm]
  exact L2.inner_indicatorConstLp_one (𝕜:=ℝ) _ _ _

/-- Full P of a genuine indicator has values in [0,1] with respect to
the exact induced area measure (and hence any finite scaling of it). -/
theorem fullP_indicator_range (hM:Hypersurface M){s:ℝ}(hs:0<s)
    {S:Set (E (n+2))}(hS:MeasurableSet S):
    ∀ᵐ q∂surfaceMeasure M,fullP hM s (surfaceIndicator hM S hS) q∈Icc (0:ℝ) 1:=by
  have hAE:=surfaceIndicator_ae hM hS
  have hLo:∀ᵐ q∂surfaceMeasure M,0≤surfaceIndicator hM S hS q:=
    hAE.mono (fun q h=> h.symm ▸ indicator_nonneg (fun _ _=>zero_le_one) q)
  have hHi:∀ᵐ q∂surfaceMeasure M,surfaceIndicator hM S hS q≤surfaceOneL2 hM q:=by
    filter_upwards[hAE,surfaceL2_ae hM (fun _=>1) continuous_const] with q hq h1
    rw[hq]
    change S.indicator (fun _=>(1:ℝ)) q≤surfaceL2 hM (fun _=>1) continuous_const q
    rw[h1]
    exact indicator_le_self' (fun _ _=>zero_le_one) _
  have hUpper:=fullP_mono hM hs hHi
  have hOne:fullP hM s (surfaceOneL2 hM)=surfaceOneL2 hM:=by
    simpa only[one_smul] using fullP_constant hM s 1
  rw[hOne] at hUpper
  filter_upwards[fullP_nonneg hM hs hLo,hUpper,surfaceL2_ae hM (fun _=>1) continuous_const] with q hlo hhi hone
  exact ⟨hlo,hhi.trans_eq hone⟩

theorem mul_surface_integral_eq_scaled (hM:Hypersurface M)(κ:ℝ)(hκ:0≤κ)
    (f:E (n+2)→ℝ):
    κ*(∫ q,f q∂surfaceMeasure M)=∫ q,f q∂(ENNReal.ofReal κ • surfaceMeasure M):=by
  rw[integral_smul_measure,ENNReal.toReal_ofReal hκ,smul_eq_mul]

theorem mul_surface_setIntegral_eq_scaled (hM:Hypersurface M)(κ:ℝ)(hκ:0≤κ)
    (f:E (n+2)→ℝ)(S:Set (E (n+2))):
    κ*(∫ q in S,f q∂surfaceMeasure M)=∫ q in S,f q∂(ENNReal.ofReal κ • surfaceMeasure M):=by
  rw[Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal hκ,smul_eq_mul]

/-- Actual self-adjoint identity of the normal Markov resolvent, with
the same arbitrary finite nonnegative area scaling. -/
theorem actual_fullP_indicator_symmetry (hM:Hypersurface M){s κ:ℝ}(hs:0<s)(hκ:0≤κ)
    {S:Set (E (n+2))}(hS:MeasurableSet S)(f:ScalarL2 M):
    (∫ q in S,fullP hM s f q∂(ENNReal.ofReal κ • surfaceMeasure M))=
      ∫ q,f q*fullP hM s (surfaceIndicator hM S hS) q∂(ENNReal.ofReal κ • surfaceMeasure M):=by
  rw[←mul_surface_setIntegral_eq_scaled hM κ hκ,←mul_surface_integral_eq_scaled hM κ hκ,
    ←surfaceIndicator_inner hM hS,fullP_symmetric hM hs,L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with q
  exact Real.inner_apply _ _

/-- Total mass of the actual stationary resolvent density. -/
theorem actual_fullP_indicator_mass (hM:Hypersurface M){s κ:ℝ}(hs:0<s)(hκ:0≤κ)
    {S:Set (E (n+2))}(hS:MeasurableSet S):
    (∫ q,fullP hM s (surfaceIndicator hM S hS) q∂(ENNReal.ofReal κ • surfaceMeasure M))=
      (ENNReal.ofReal κ • surfaceMeasure M).real S:=by
  let μ:=ENNReal.ofReal κ • surfaceMeasure M
  have hOne:fullP hM s (surfaceOneL2 hM)=surfaceOneL2 hM:=by
    simpa only[one_smul] using fullP_constant hM s 1
  have H:=actual_fullP_indicator_symmetry hM hs hκ hS (surfaceOneL2 hM)
  rw[hOne] at H
  have hAE:∀ᵐ q∂μ,surfaceOneL2 hM q=1:=Measure.ae_smul_measure
    (surfaceL2_ae hM (fun _=>1) continuous_const) _
  have hL:(∫ q in S,surfaceOneL2 hM q∂μ)=μ.real S:=by
    rw[setIntegral_congr_ae hS (hAE.mono (fun _ h _=>h))]
    simp[Measure.real,integral_const,smul_eq_mul]
  change (∫ q in S,surfaceOneL2 hM q∂μ)=_ at H
  rw[hL] at H
  have hR:(∫ q,surfaceOneL2 hM q*fullP hM s (surfaceIndicator hM S hS) q∂μ)=
      ∫ q,fullP hM s (surfaceIndicator hM S hS) q∂μ:=
    integral_congr_ae (hAE.mono (fun q h=>by
      change surfaceOneL2 hM q*fullP hM s (surfaceIndicator hM S hS) q=_
      rw[h,one_mul]))
  rw[hR] at H
  exact H.symm

/-- The cross integral identifies the actual two-set mixing mass even
when both sets depend on the chosen configuration. -/
theorem actual_fullP_indicator_cross (hM:Hypersurface M){s κ:ℝ}(hs:0<s)(hκ:0≤κ)
    {S T:Set (E (n+2))}(hS:MeasurableSet S)(hT:MeasurableSet T):
    (∫ q in S,fullP hM s (surfaceIndicator hM T hT) q∂(ENNReal.ofReal κ • surfaceMeasure M))=
      ∫ q in T,fullP hM s (surfaceIndicator hM S hS) q∂(ENNReal.ofReal κ • surfaceMeasure M):=by
  rw[actual_fullP_indicator_symmetry hM hs hκ hS]
  have hAE:surfaceIndicator hM T hT=ᵐ[ENNReal.ofReal κ • surfaceMeasure M]
      T.indicator (fun _=>(1:ℝ)):=Measure.ae_smul_measure (surfaceIndicator_ae hM hT) _
  rw[←integral_indicator hT]
  apply integral_congr_ae
  filter_upwards[hAE] with q hq
  rw[hq]
  by_cases h:q∈T <;> simp[h]

end YauGap.Limit
