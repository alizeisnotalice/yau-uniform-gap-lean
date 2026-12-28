module

public import YauGap.Limit.PhysicalCoverBudgets
public import YauGap.Sampling.LocalChamberVolume

@[expose] public noncomputable section

open scoped ENNReal Topology BigOperators ContDiff Classical
open Filter MeasureTheory Metric Set Finset
namespace YauGap.Limit
open Harmonic Sampling Geometry Separation

variable {n:ℕ}

/-- The disjoint weights are controlled by the *actual* weighted volume
inequality for the common-trace smooth chamber profile. This is (6.8),
including the genuine spherical lower volume and density-radius
comparability; the profile equals one on each original ball. -/
theorem physical_packing_weight_bound (n:ℕ)(hn:0<n){θ:ℝ}(hθ:0<θ)(hθsmall:20*θ≤1/4):
    ∃ δ₀ C:ℝ,0<δ₀∧δ₀≤1/3∧0≤C ∧
    ∀ {δ:ℝ},0<δ→δ≤δ₀→
    ∀ {M:Set (E (n+2))}(hM:Hypersurface M){c:Round n→Bool}(hc:GlobalSides (wall M) c)
    (κ:ℝ){σ:ℝ}(hσ:0<σ)
    (B:Bool→E (n+2)→ℝ)(hB:∀s,ContDiff ℝ ∞ (B s))(hTrace:EqOn (B false) (B true) M)
    (s:Finset (E (n+2))),
    let d:=physicalDensityRadius M κ σ δ
    (∀x∈s,x∈unitSphere n)→
    (s:Set (E (n+2))).PairwiseDisjoint (fun x=>ball x (θ*d x))→
    (∀x∈s,∀y∈ball x (θ*d x)∩unitSphere n,
      d y<δ/4 ∧ glueSphereRegions M c B y=1)→
    ∑ x∈s,σ*d x^(n-1) ≤ C*(
      σ*(∫ y,‖glueSphereRegions M c (roundGradient∘B) y.val‖^2
        ∂samplingSphereVolume (F:=E (n+2)) (n+1))+
      (∫ y,(glueSphereRegions M c B y.val)^2∂volumeSphereTraceMeasure M (ENNReal.ofReal κ))+
      (∫ y,‖surfaceGradient M (B true) y‖^2∂(ENNReal.ofReal κ • surfaceMeasure M))) :=by
  classical
  obtain ⟨δ₀,K,hδ₀,hδsmall,hK,hVolume⟩:=exists_weighted_volume_cost_glued_chambers n hn
  obtain ⟨v,V,hv,hV,hVol⟩:=Spectral.normal_chain_sphere_ball_volume n
  let a:ℝ:=(physicalRadiusConstant n)^2
  let h:ℝ:=v*θ^(n+1)
  have ha:0<a:=pow_pos (zero_lt_one.trans_le (physicalRadiusConstant_ge_one n)) _
  have hh:0<h:=mul_pos hv (pow_pos hθ _)
  refine ⟨δ₀,K/(a⁻¹*h),hδ₀,hδsmall,div_nonneg hK (mul_nonneg (inv_nonneg.mpr ha.le) hh.le),?_⟩
  intro δ hδ hδle M hM c hc κ σ hσ B hB hTrace s
  intro d hs hDisj hBand
  let S:=sphere (0:E (n+2)) 1
  let μ:=volumeSphereTraceMeasure M (ENNReal.ofReal κ)
  let ν:=samplingSphereVolume (F:=E (n+2)) (n+1)
  let dS:=densityRadius μ n σ δ
  let Z:S→ℝ:=fun y=>glueSphereRegions M c B y.val
  let g:S→ℝ:={y|dS y<δ/4}.indicator (fun y=>σ*(Z y)^2/(dS y)^2)
  let A:E (n+2)→Set S:=fun x=>Subtype.val ⁻¹' ball x (θ*d x)
  letI:IsFiniteMeasure μ:=volumeSphereTraceMeasure_isFinite hM ENNReal.ofReal_ne_top
  letI:IsFiniteMeasure ν:=samplingSphereVolume_isFiniteMeasure (n+1) (by simp[E,Nat.add_assoc])
  have hδ₁:δ≤1:=hδle.trans (hδsmall.trans (by norm_num))
  obtain ⟨l,hl,hLower⟩:=physicalDensityRadius_positive hM hn κ hσ hδ hδ₁
  have hPos (q:E (n+2))(hq:q∈unitSphere n):0<d q:=hl.trans_le (hLower q hq).1
  have hEq (y:S):d y.val=dS y:=physicalDensityRadius_eq_subtype hM κ σ δ y
  have hDS (y:S):l≤dS y:=by
    rw[←hEq]
    exact (hLower y.val (mem_sphere_zero_iff_norm.mp y.property)).1
  have hdMeas:Measurable dS:=measurable_densityRadius_for_volume μ n hσ.le hδ.le hl hDS
  have hSet:MeasurableSet {y|dS y<δ/4}:=measurableSet_lt hdMeas measurable_const
  obtain ⟨hInt,hBound⟩:=hVolume δ hδ hδle hM hc (ENNReal.ofReal κ)
    ENNReal.ofReal_ne_top σ hσ B hB hTrace
  have hI:IntegrableOn (fun y:S=>σ*(Z y)^2/(dS y)^2) {y|dS y<δ/4} ν:=by
    change IntegrableOn (fun y:S=>σ*(Z y)^2/(dS y)^2) {y|dS y<δ/4} ν
    rw[show (fun y:S=>σ*(Z y)^2/(dS y)^2) = (fun y:S=>σ*((Z y)^2/(dS y)^2)) by funext y;ring]
    exact hInt.const_mul σ
  have hG:Integrable g ν:=(integrable_indicator_iff hSet).2 hI
  have hG0 (y:S):0≤g y:=indicator_nonneg (fun _ _=>div_nonneg
    (mul_nonneg hσ.le (sq_nonneg _)) (sq_nonneg _)) y
  have hAM (x:E (n+2))(_hx:x∈s):MeasurableSet (A x):=
    measurableSet_ball.preimage measurable_subtypeVal
  have hAD (x:E (n+2))(hx:x∈s)(z:E (n+2))(hz:z∈s)(hne:x≠z):Disjoint (A x) (A z):=
    (hDisj hx hz hne).preimage _
  have hAv (x:E (n+2))(hx:x∈s):h*(d x)^(n+1)≤ν.real (A x):=by
    have hSmall:θ*d x≤1/2:=by
      calc
        θ*d x≤θ*δ:=mul_le_mul_of_nonneg_left (hLower x (hs x hx)).2 hθ.le
        _≤θ*1:=mul_le_mul_of_nonneg_left hδ₁ hθ.le
        _≤1/2:=by linarith
    have hMass:ν.real (A x)=(sphereVolume n).real (ball x (θ*d x)):=by
      unfold Measure.real
      have hMap:ν.map Subtype.val=sphereVolume n:=by
        rw[map_samplingSphereVolume]
        exact (Spectral.bessel_trace_sphere_volume_eq n).symm
      rw[←hMap,Measure.map_apply measurable_subtypeVal measurableSet_ball]
    rw[hMass]
    have H: v*(θ*d x)^(n+1)≤(sphereVolume n).real (ball x (θ*d x)):=
      (hVol x (hs x hx) _ (mul_pos hθ (hPos x (hs x hx))) hSmall).1
    simpa only[h,mul_pow,mul_assoc] using H
  have hDen (x:E (n+2))(hx:x∈s)(y:S)(hy:y∈A x):
      a⁻¹*σ/(d x)^2≤g y:=by
    have hyS:y.val∈unitSphere n:=mem_sphere_zero_iff_norm.mp y.property
    have hyBall:y.val∈ball x (θ*d x):=hy
    obtain ⟨hyCap,hyZ⟩:=hBand x hx y.val ⟨hyBall,hyS⟩
    have hdist:dist y.val x≤d x/4:=by
      refine (mem_ball.mp hyBall).le.trans ?_
      have hq:θ≤1/4:=by linarith
      calc
        θ*d x≤(1/4)*d x:=mul_le_mul_of_nonneg_right hq (hPos x (hs x hx)).le
        _=d x/4:=by ring
    have hcomp: d y.val≤physicalRadiusConstant n*d x:=
      (physicalDensityRadius_near hM hn κ hσ hδ hδ₁ (hs x hx) hyS hdist).2
    have hySmall:dS y<δ/4:=(hEq y) ▸ hyCap
    have h1:Z y=1:=hyZ
    have hgval:g y=σ/(d y.val)^2:=by
      unfold g
      rw[indicator_of_mem hySmall,h1,one_pow,mul_one,←hEq]
    rw[hgval]
    have hYpos:=hPos y.val hyS
    have hXpos:=hPos x (hs x hx)
    have hP: (d y.val)^2≤a*(d x)^2:=by
      unfold a
      rw[←mul_pow]
      exact pow_le_pow_left₀ hYpos.le hcomp _
    have hDiv:σ/(a*(d x)^2)≤σ/(d y.val)^2:=
      div_le_div_of_nonneg_left hσ.le (sq_pos_of_pos hYpos) hP
    convert hDiv using 1 <;> field_simp[ha.ne',hXpos.ne']
  have hSum:=sum_density_cost_le_of_disjoint s ν A g n d hσ (inv_pos.mpr ha) hh
    (fun x hx=>hPos x (hs x hx)) hAM hG hG0 hAD hAv hDen
  have hIntEq:(∫ y,g y∂ν)=σ*(∫ y in {y|dS y<δ/4}, (Z y)^2/(dS y)^2∂ν):=by
    unfold g
    rw[integral_indicator hSet]
    simp_rw[mul_div_assoc]
    rw[integral_const_mul]
  rw[hIntEq] at hSum
  have hCost:σ*(∫ y in {y|dS y<δ/4}, (Z y)^2/(dS y)^2∂ν)≤_:=hBound
  have hDenPos:0<a⁻¹*h:=mul_pos (inv_pos.mpr ha) hh
  have hS:(∑ x∈s,σ*d x^(n-1))≤(σ*(∫ y in {y|dS y<δ/4},(Z y)^2/(dS y)^2∂ν))/(a⁻¹*h):=by
    have hz:(((n:ℤ)-1))=((n-1:ℕ):ℤ):=by omega
    simpa only[hz,zpow_natCast] using hSum
  refine hS.trans ?_
  rw[div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hCost hDenPos.le

end YauGap.Limit
