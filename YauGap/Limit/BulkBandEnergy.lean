module

public import YauGap.Limit.PhysicalTruncatedProfileBudget
public import YauGap.Geometry.ReillyMixedEnergy
public import YauGap.Normalization.BandPrimitive
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public noncomputable section

open scoped ENNReal Topology BigOperators ContDiff InnerProductSpace Classical
open Filter MeasureTheory Metric Set Function
namespace YauGap.Limit
open Harmonic Geometry Separation YauGap.Normal Sampling

variable {n:ℕ}{M:Set (E (n+2))}{c:Round n→Bool}

/-- Nonlinear test of the actual two-sided harmonic normal pair:
the primitive is a common trace across the real interface. This is
the exact bulk-band energy identity from §3.2. -/
theorem actual_normalPair_bulk_primitive (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {a b:E (n+2)→ℝ}(ha:ContDiff ℝ ∞ a)(hb:ContDiff ℝ ∞ b)
    (A:ActualChamberExtension hM hc a ha)
    {κ σ:ℝ}(hκ:0≤κ)(hσ:0<σ)
    (hPair:Normal.IsNormalPair hM (surfaceL2 hM a ha.continuous)
      ((κ/σ) • surfaceL2 hM b hb.continuous))
    {φ:ℝ→ℝ}(hφ:ContDiff ℝ ∞ φ):
    σ*(∫ q,deriv φ (A.value q)*‖glueSphereRegions M c (roundGradient∘A.chambers) q‖^2
      ∂sphereVolume n)=∫ q,φ (a q)*b q∂(ENNReal.ofReal κ • surfaceMeasure M):=by
  let v:=radialExtension∘A.chambers
  let u:=fun s=>φ∘v s
  obtain ⟨hv,hRad,hHarm,hTr⟩:=radial_sides_of_ae_valueSlot hM hc ha A.smooth A.rep
  have hu:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (u s) q:=
    fun s q hq=>hφ.contDiffAt.comp q (hv s q hq)
  have hUTrace:∀s,EqOn (u s) (φ∘a) M:=fun s q hq=>congrArg φ (hTr s hq)
  have H:=classical_twoSided_mixedEnergy hM hc hu hv
    (fun s _ _=>Eventually.of_forall (hRad s)) hHarm hUTrace
  let g:E (n+2)→ℝ:=fun q=>(κ/σ)*b q
  have hg:ContDiff ℝ ∞ g:=contDiff_const.mul hb
  have hG:surfaceL2 hM g hg.continuous=(κ/σ) • surfaceL2 hM b hb.continuous:=
    surfaceL2_mul hM hb.continuous (κ/σ)
  have hPairG:Normal.IsNormalPair hM (surfaceL2 hM a ha.continuous) (surfaceL2 hM g hg.continuous):=
    hG.symm ▸ hPair
  have hCharge:EqOn g (sphereTraceCharge M c v) M:=
    eqOn_sphereTraceCharge_of_normalPair hM hc ha hg A.smooth A.rep hPairG
  have hEq:EqOn (glueSphereRegions M c (fun s q=>⟪gradient (u s) q,gradient (v s) q⟫_ℝ))
      (fun q=>deriv φ (A.value q)*‖glueSphereRegions M c (roundGradient∘A.chambers) q‖^2)
      (sphere (0:E (n+2)) 1\M):=by
    intro q hq
    have hqS:‖q‖=1:=mem_sphere_zero_iff_norm.mp hq.1
    rw[←region_union M c] at hq
    have hSide (s:Bool)(hs:q∈region M c s):
        glueSphereRegions M c (fun t y=>⟪gradient (u t) y,gradient (v t) y⟫_ℝ) q=
          deriv φ (A.value q)*‖glueSphereRegions M c (roundGradient∘A.chambers) q‖^2:=by
      rw[eqOn_glueSphereRegions _ s hs]
      have hA:A.value q=A.chambers s q:=eqOn_glueSphereRegions _ s hs
      rw[hA,eqOn_glueSphereRegions _ s hs]
      change ⟪gradient (φ∘v s) q,gradient (v s) q⟫_ℝ=
        deriv φ (A.chambers s q)*‖roundGradient (A.chambers s) q‖^2
      have hD:HasFDerivAt (φ∘v s) (deriv φ (v s q) • fderiv ℝ (v s) q) q:=
        (hφ.differentiable (by simp) (v s q)).hasDerivAt.comp_hasFDerivAt q ((hv s q (subset_closure hs)).differentiableAt (by simp)).hasFDerivAt
      rw[inner_gradient_left,hD.fderiv,smul_apply,←inner_gradient_left,
        real_inner_self_eq_norm_sq,smul_eq_mul]
      have hV:v s q=A.chambers s q:=radialExtension_eq_on_unit _ hqS
      have hGrad:gradient (v s) q=roundGradient (A.chambers s) q:=
        gradient_radialExtension_eq_sphereProjectedGradient hqS ((A.smooth s).differentiable (by simp) q)
      rw[hV,hGrad]
    exact hq.elim (hSide false) (hSide true)
  have hChargeEq:EqOn (fun q=>(φ∘a) q*sphereTraceCharge M c v q)
      (fun q=>(κ/σ)*(φ (a q)*b q)) M:=by
    intro q hq
    change φ (a q)*sphereTraceCharge M c v q = _
    rw[←hCharge hq]
    change φ (a q)*((κ/σ)*b q)=_
    ring
  rw[setIntegral_congr_fun (isClosed_sphere.measurableSet.diff hM.1.measurableSet) hEq,
    setIntegral_congr_fun hM.1.measurableSet hChargeEq] at H
  change _=∫ q,(κ/σ)*(φ (a q)*b q)∂surfaceMeasure M at H
  rw[sphereVolume_eq_twoSided hM,integral_const_mul] at H
  rw[H,integral_smul_measure,ENNReal.toReal_ofReal hκ,smul_eq_mul]
  field_simp[hσ.ne']


/-- Actual bulk-band bound with only the truncated 3/2 tails furnished
by normalization. The compact positive input band does not require any
bound on the total renormalized area. -/
theorem exists_actual_bulk_band_bound {W:ℝ}(hW:0≤W):
    ∃K:ℝ,0≤K∧∀{n:ℕ}{M:Set (E (n+2))}(hM:Hypersurface M){c:Round n→Bool}
      (hc:GlobalSides (wall M) c)
      {a b:E (n+2)→ℝ}(ha:ContDiff ℝ ∞ a)(hb:ContDiff ℝ ∞ b)
      (A:ActualChamberExtension hM hc a ha){κ σ:ℝ}(hκ:0≤κ)(hσ:0<σ),
      Normal.IsNormalPair hM (surfaceL2 hM a ha.continuous) ((κ/σ) • surfaceL2 hM b hb.continuous) →
      (∫ q in {q|1/8 < |a q|}, |a q|^(3/2:ℝ)∂(ENNReal.ofReal κ • surfaceMeasure M))≤W→
      (∫ q in {q|1 < |b q|}, |b q|^(3/2:ℝ)∂(ENNReal.ofReal κ • surfaceMeasure M))≤W→
      σ*(∫ q in {q|A.value q.val∈Icc (1/4:ℝ) 4},
        ‖glueSphereRegions M c (roundGradient∘A.chambers) q.val‖^2
          ∂samplingSphereVolume (F:=E (n+2)) (n+1))≤K:=by
  obtain ⟨φ,D,hD,hφ,hφB,hφzero,hφd,hBand⟩:=Normalization.exists_valueBand_primitive
    (show (0:ℝ)<1/4 by norm_num) (show (1/4:ℝ)≤4 by norm_num)
  let K:=D*((1/8:ℝ)^(-3/2:ℝ)*W+W)
  have hK:0≤K:=by dsimp[K];positivity
  refine ⟨K,hK,?_⟩
  intro n M hM c hc a b ha hb A κ σ hκ hσ hPair haTail hbTail
  let μ:=ENNReal.ofReal κ • surfaceMeasure M
  let S:={q:E (n+2)|1/8 < |a q|}
  let T:={q:E (n+2)|1 < |b q|}
  let U:={q:E (n+2)|A.value q∈Icc (1/4:ℝ) 4}
  let F:E (n+2)→ℝ:=fun q=>‖glueSphereRegions M c (roundGradient∘A.chambers) q‖^2
  have hS:MeasurableSet S:=measurableSet_lt measurable_const ha.continuous.abs.measurable
  have hT:MeasurableSet T:=measurableSet_lt measurable_const hb.continuous.abs.measurable
  have hU:MeasurableSet U:=isClosed_Icc.measurableSet.preimage A.measurable_value
  have hInt:Integrable F (sphereVolume n):=integrable_glued_roundGradient_sq hM hc A.chambers A.smooth
  have hDMeas:Measurable (fun q=>deriv φ (A.value q)):=
    (hφ.continuous_deriv (by simp : (1:ℕ∞ω)≤(∞:ℕ∞ω))).measurable.comp A.measurable_value
  have hIntD:Integrable (fun q=>deriv φ (A.value q)*F q) (sphereVolume n):=by
    exact hInt.bdd_mul hDMeas.aestronglyMeasurable (Eventually.of_forall (fun q=>
      show ‖deriv φ (A.value q)‖≤1 by rw[Real.norm_eq_abs,abs_of_nonneg (hφd _).1];exact (hφd _).2))
  have hPt (q:E (n+2)):U.indicator F q≤deriv φ (A.value q)*F q:=by
    by_cases h:q∈U
    · rw[indicator_of_mem h]
      have hv:A.value q∈Icc (1/4:ℝ) 4:=h
      have hA0:0≤A.value q:=by linarith[hv.1]
      have hder:1≤deriv φ (A.value q):=
        hBand _ (by rw[abs_of_nonneg hA0];exact hv.1) (by rw[abs_of_nonneg hA0];exact hv.2)
      exact le_mul_of_one_le_left (sq_nonneg _) hder
    · rw[indicator_of_notMem h]
      exact mul_nonneg (hφd _).1 (sq_nonneg _)
  have hIne:=integral_mono (hInt.indicator hU) hIntD hPt
  rw[integral_indicator hU] at hIne
  have hBulk:σ*(∫ q in U,F q∂sphereVolume n) ≤ ∫ q,φ (a q)*b q∂μ:=
    (mul_le_mul_of_nonneg_left hIne hσ.le).trans_eq (actual_normalPair_bulk_primitive hM hc ha hb A hκ hσ hPair hφ)
  have hIntA:Integrable (fun q=>|a q|^(3/2:ℝ)) μ:=
    (surface_integrable_of_continuousOn hM (ha.continuous.abs.rpow_const
      (fun _=>Or.inr (by norm_num))).continuousOn).smul_measure ENNReal.ofReal_ne_top
  have hIntB:Integrable (fun q=>|b q|^(3/2:ℝ)) μ:=
    (surface_integrable_of_continuousOn hM (hb.continuous.abs.rpow_const
      (fun _=>Or.inr (by norm_num))).continuousOn).smul_measure ENNReal.ofReal_ne_top
  have hIP:Integrable (fun q=>φ (a q)*b q) μ:=
    (surface_integrable_of_continuousOn hM
      ((hφ.continuous.comp ha.continuous).mul hb.continuous).continuousOn).smul_measure ENNReal.ofReal_ne_top
  let g:E (n+2)→ℝ:=fun x=>(1/8:ℝ)^(-3/2:ℝ)*S.indicator (fun q=>|a q|^(3/2:ℝ)) x
  let h:E (n+2)→ℝ:=T.indicator (fun q=>|b q|^(3/2:ℝ))
  have hg:Integrable g μ:=(hIntA.indicator hS).const_mul _
  have hh:Integrable h μ:=hIntB.indicator hT
  have hgn (x:E (n+2)):0≤g x:=mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (indicator_nonneg (fun _ _=>Real.rpow_nonneg (abs_nonneg _) _) _)
  have hhn (x:E (n+2)):0≤h x:=indicator_nonneg (fun _ _=>Real.rpow_nonneg (abs_nonneg _) _) _
  have hPoint (x:E (n+2)):φ (a x)*b x≤D*(g x+h x):=by
    by_cases hx:x∈S
    · have ha1:0 < |a x|:=by exact (show (0:ℝ)<1/8 by norm_num).trans hx
      have ha2:(1/8:ℝ)^(-3/2:ℝ)* |a x|^(3/2:ℝ)≥1:=by
        have hp:=Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<1/8 by norm_num) (show (1/8:ℝ)≤ |a x| from hx.le) (by norm_num: (-3/2:ℝ)≤0)
        have H:=mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg (abs_nonneg (a x)) (3/2:ℝ))
        rw[←Real.rpow_add ha1,show (-3/2:ℝ)+3/2=0 by ring,Real.rpow_zero] at H
        exact H
      have hg1:1≤g x:=by dsimp[g];rwa[indicator_of_mem hx]
      have hb1:|b x| ≤ g x+h x:=by
        by_cases hy:x∈T
        · have hb2:(1:ℝ) < |b x|:=hy
          have hbpow:|b x| ≤  |b x|^(3/2:ℝ):=by
            nth_rw 1 [←Real.rpow_one |b x|]
            exact Real.rpow_le_rpow_of_exponent_le hb2.le (by norm_num)
          exact hbpow.trans (by dsimp[h];rw[indicator_of_mem hy];linarith[hgn x])
        · have hb2:|b x| ≤ 1:=le_of_not_gt hy
          linarith[hhn x]
      calc
        _ ≤ |φ (a x)*b x|:=le_abs_self _
        _=|φ (a x)| * |b x|:=abs_mul _ _
        _≤D* |b x|:=mul_le_mul_of_nonneg_right (hφB _) (abs_nonneg _)
        _≤_:=mul_le_mul_of_nonneg_left hb1 hD
    · have hzero:φ (a x)=0:=by
        have hbnd:|a x|≤(1/8:ℝ):=le_of_not_gt hx
        exact hφzero _ (by linarith)
      rw[hzero,zero_mul]
      exact mul_nonneg hD (add_nonneg (hgn x) (hhn x))
  have hEst:=integral_mono hIP ((hg.add hh).const_mul D) hPoint
  have hGInt:(∫ x,g x∂μ)=(1/8:ℝ)^(-3/2:ℝ)*(∫ x in S,|a x|^(3/2:ℝ)∂μ):=by
    dsimp[g];rw[integral_const_mul,integral_indicator hS]
  have hHInt:(∫ x,h x∂μ)=∫ x in T,|b x|^(3/2:ℝ)∂μ:=by
    dsimp[h];rw[integral_indicator hT]
  change _≤∫ x,D*(g x+h x)∂μ at hEst
  rw[integral_const_mul,integral_add hg hh,hGInt,hHInt] at hEst
  have hCost:∫ q,φ (a q)*b q∂μ≤K:=hEst.trans
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left haTail
      (Real.rpow_nonneg (by norm_num) _)) hbTail) hD)
  have hMap:(samplingSphereVolume (F:=E (n+2)) (n+1)).map Subtype.val=sphereVolume n:=by
    rw[map_samplingSphereVolume,←Spectral.bessel_trace_sphere_volume_eq]
  let e:=MeasurableEmbedding.subtypeVal (isClosed_sphere.measurableSet :
    MeasurableSet (sphere (0:E (n+2)) 1))
  have hIMap:=e.integral_map (μ:=samplingSphereVolume (F:=E (n+2)) (n+1)) (g:=U.indicator F)
  rw[hMap,integral_indicator hU] at hIMap
  have hSubInd:U.indicator F∘Subtype.val=
      (Subtype.val ⁻¹' U).indicator (F∘(Subtype.val:sphere (0:E (n+2)) 1→E (n+2))):=by
    funext q
    by_cases hq:q.val∈U <;> simp[hq]
  change (∫ x in U,F x∂sphereVolume n)=∫ q,(U.indicator F∘Subtype.val) q∂samplingSphereVolume (F:=E (n+2)) (n+1) at hIMap
  rw[hSubInd,integral_indicator (hU.preimage measurable_subtypeVal)] at hIMap
  have hFin:σ*(∫ q in (Subtype.val:sphere (0:E (n+2)) 1→E (n+2)) ⁻¹' U,
      (F∘Subtype.val) q∂samplingSphereVolume (F:=E (n+2)) (n+1))≤K:=by
    rw[←hIMap]
    exact hBulk.trans hCost
  exact hFin

end YauGap.Limit
