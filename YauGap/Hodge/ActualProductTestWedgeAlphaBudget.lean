module
public import YauGap.Hodge.ActualProductTestWedgeAlphaPhysical
public import YauGap.Hodge.ActualProductTestProfileConstants

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators NNReal
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem actualProduct_wedge_smul_left (s:ℝ)(u v:V):
    rootWedgeSquared (s•u) v=s^2*rootWedgeSquared u v:=by
  unfold rootWedgeSquared
  rw[norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,mul_pow]
  ring

theorem actualProduct_alpha_field_norm (c:Fin 5→ℝ)(v:Fin 5→V){D A r:ℝ}
    (hD:0≤D)(hA:0≤A)(hr:0<r)(hc:∀l,|c l|≤D)(hv:∀l,‖v l‖≤A/r):
    ‖∑l,c l•v l‖≤(5*D*A)/r:=by
  calc
    _≤∑l,‖c l•v l‖:=norm_sum_le _ _
    _≤∑_l:Fin 5,D*(A/r):=sum_le_sum fun l _=>by
      rw[norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hc l) (hv l) (norm_nonneg _) hD
    _=_:=by simp;ring

/-- The exact physical alpha form is controlled by the unscaled
potential and the five genuine wedge energies. The overlap coefficient
is independent of the number of spatial scales. -/
theorem actualProduct_alpha_scaled_point {ι:Type*}[Fintype ι]
    (a b U:ι→V→ℝ)(u:ι→V)(v:ι→Fin 5→V)(χ:ι→ℝ)(x:V)(N:ℕ)
    (r:ι→ℝ)(hr:∀i,0<r i){s D A:ℝ}(hD:0≤D)(hA:0≤A)
    (hN:((univ:Finset ι).filter (fun i=>χ i≠0)).card≤N)
    (hZero:∀i,χ i=0→gradient (radialExtension (b i)) x=0)
    (hAVal:∀i,a i x=s*U i x)
    (hAGrad:∀i,gradient (radialExtension (a i)) x=s•u i)
    (hV:∀i l,‖v i l‖≤A/r i)
    (hB:∀i,∃c:Fin 5→ℝ,(∀l,|c l|≤D)∧
      gradient (radialExtension (b i)) x=∑l,c l•v i l):
    ‖actualProductForm a b x‖^2≤(N:ℝ)*s^2*(5*D*A)^2*(∑i,(U i x)^2/(r i)^2)∧
    actualProductExteriorEnergy a b x≤(N:ℝ)*s^2*5*D^2*(∑i,∑l,rootWedgeSquared (u i) (v i l)):=by
  choose c hc he using hB
  obtain ⟨hVal,hExt⟩:=actualProduct_alpha_overlap_point a b χ x N hN hZero
  have hPt(i:ι):‖a i x•gradient (radialExtension (b i)) x‖^2≤s^2*(5*D*A)^2*((U i x)^2/(r i)^2):=by
    rw[hAVal,he,norm_smul,Real.norm_eq_abs,abs_mul,mul_pow,mul_pow,sq_abs,sq_abs]
    have hGrad:=actualProduct_alpha_field_norm (c i) (v i) hD hA (hr i) (hc i) (hV i)
    have hh:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hGrad 2)
      (show 0≤s^2*(U i x)^2 by positivity)
    refine hh.trans_eq ?_
    rw[div_pow]
    ring
  have hEx(i:ι):rootWedgeSquared (gradient (radialExtension (a i)) x) (gradient (radialExtension (b i)) x)
      ≤s^2*5*D^2*(∑l,rootWedgeSquared (u i) (v i l)):=by
    rw[hAGrad,he,actualProduct_wedge_smul_left]
    have H:=actualProduct_wedge_other_linear (u i) (c i) (v i) hD (hc i)
    rw[show (Fintype.card (Fin 5):ℝ)=5 by norm_num] at H
    exact (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans_eq (by ring)
  constructor
  · exact hVal.trans ((mul_le_mul_of_nonneg_left (sum_le_sum fun i _=>hPt i) (Nat.cast_nonneg _)).trans_eq
      (by rw[←mul_sum];ring))
  · exact hExt.trans ((mul_le_mul_of_nonneg_left (sum_le_sum fun i _=>hEx i) (Nat.cast_nonneg _)).trans_eq
      (by rw[←mul_sum];ring))

theorem actualProduct_ofReal_integral_bound {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℝ)(h:0≤ᵐ[μ] f):
    ENNReal.ofReal (∫x,f x∂μ)≤∫⁻x,ENNReal.ofReal (f x)∂μ:=by
  by_cases hf:Integrable f μ
  · rw[ofReal_integral_eq_lintegral_ofReal hf h]
  · rw[integral_undef hf,ENNReal.ofReal_zero];exact zero_le

/-- Finite nonnegative sum of physical lintegrals, without any
integrability assumption on their pointwise majorized left side. -/
theorem actualProduct_scaled_sum_integral {ι:Type*}[Fintype ι](ν:Measure V)
    {f:V→ℝ}(g:ι→V→ℝ)(hg:∀j, AEMeasurable (ENNReal.ofReal∘g j) ν)
    (hgn:∀j,0≤ᵐ[ν] g j){C W:ℝ}(hC:0≤C)(hW:0≤W)
    (hf:0≤ᵐ[ν] f)(hPt:∀ᵐ x∂ν,f x≤C*(∑j,g j x))
    (hSum:∑j,(∫⁻x,ENNReal.ofReal (g j x)∂ν)≤ENNReal.ofReal W):
    (∫x,f x∂ν)≤C*W:=by
  have hgn':∀ᵐ x∂ν,∀j,0≤g j x:=(ae_all_iff.2 hgn)
  have hAll:∀ᵐ x∂ν,ENNReal.ofReal (f x)≤ENNReal.ofReal C*(∑j,ENNReal.ofReal (g j x)):=by
    filter_upwards[hPt,hgn'] with x hx hnx
    calc
      _≤ENNReal.ofReal (C*(∑j,g j x)):=ENNReal.ofReal_le_ofReal hx
      _=_:=by rw[ENNReal.ofReal_mul hC,ENNReal.ofReal_sum_of_nonneg fun j _=>hnx j]
  have hMeas:∀j∈(univ:Finset ι),AEMeasurable (fun x=>ENNReal.ofReal (g j x)) ν:=fun j _=>hg j
  have hL:ENNReal.ofReal (∫x,f x∂ν)≤ENNReal.ofReal C*ENNReal.ofReal W:=by
    calc
      _≤∫⁻x,ENNReal.ofReal (f x)∂ν:=actualProduct_ofReal_integral_bound ν f hf
      _≤∫⁻x,ENNReal.ofReal C*(∑j,ENNReal.ofReal (g j x))∂ν:=lintegral_mono_ae hAll
      _=ENNReal.ofReal C*(∑j,∫⁻x,ENNReal.ofReal (g j x)∂ν):=by
        rw[lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum' _ hMeas]
      _≤_:=mul_le_mul_right hSum _
  rw[←ENNReal.ofReal_mul hC] at hL
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC hW)).mp hL

end YauGap.Hodge
