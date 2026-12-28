module

public import YauGap.Sampling.LocalPositiveHolder

@[expose] public section

namespace YauGap.Sampling
open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The actual nonnegative integral operator of a jointly measurable kernel. -/
noncomputable def localKernelAction (μ : Measure X) (K : X→X→ℝ≥0∞)
    (f : X→ℝ≥0∞) (x : X) : ℝ≥0∞ := ∫⁻ y,K x y*f y ∂μ

theorem measurable_localKernelAction (μ : Measure X) [SFinite μ]
    (K : X→X→ℝ≥0∞) (hK : Measurable (Function.uncurry K))
    (f : X→ℝ≥0∞) (hf : Measurable f) : Measurable (localKernelAction μ K f) :=
  Measurable.lintegral_prod_right' ((hK).mul (hf.comp measurable_snd))

theorem local_kernel_young_factor {p r q : ℝ} (hp : 0<p) (hr : 0<r)
    (hq : 0<q) (hpr : p≤q) (hrr : r≤q)
    (a c : ℝ≥0∞) :
    (a^r*c^p)^(1/q)*(a^r)^(1/r-1/q)*(c^p)^(1/p-1/q)=a*c := by
  have hb : 0≤1/r-1/q := sub_nonneg.mpr (one_div_le_one_div_of_le hr hrr)
  have hc : 0≤1/p-1/q := sub_nonneg.mpr (one_div_le_one_div_of_le hp hpr)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq.le)]
  calc
    _=((a^r)^(1/q)*(a^r)^(1/r-1/q))*((c^p)^(1/q)*(c^p)^(1/p-1/q)) := by ring
    _=(a^r)^(1/r)*(c^p)^(1/p) := by
      rw [←ENNReal.rpow_add_of_nonneg _ _ (one_div_nonneg.mpr hq.le) hb,
          ←ENNReal.rpow_add_of_nonneg _ _ (one_div_nonneg.mpr hq.le) hc]
      congr 2 <;> ring
    _=_ := by
      rw [←ENNReal.rpow_mul,←ENNReal.rpow_mul,mul_one_div_cancel hr.ne',
        mul_one_div_cancel hp.ne',ENNReal.rpow_one,ENNReal.rpow_one]

/-- General Young gain: no translation or Euclidean measure assumption is
used. Both row and column powers are bounded for the same kernel and measure.
The endpoints p=1 and q=r are included by zero-weight Hölder. -/
theorem local_kernel_young_gain (μ : Measure X) [SFinite μ]
    {p r q : ℝ} (hp : 1≤p) (hr : 1≤r) (hpr : p≤q) (hrr : r≤q)
    (hrel : 1+1/q=1/p+1/r)
    (K : X→X→ℝ≥0∞) (hK : Measurable (Function.uncurry K))
    (B : ℝ≥0∞)
    (hrow : ∀ x, (∫⁻ y,K x y^r ∂μ)≤B)
    (hcol : ∀ y, (∫⁻ x,K x y^r ∂μ)≤B)
    (f : X→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x,(localKernelAction μ K f x)^q ∂μ)≤
      B^(q/r)*(∫⁻ y,f y^p ∂μ)^(q/p) := by
  have hp0 : 0<p := lt_of_lt_of_le zero_lt_one hp
  have hr0 : 0<r := lt_of_lt_of_le zero_lt_one hr
  have hq0 : 0<q := hp0.trans_le hpr
  let a := 1/q
  let b := 1/r-1/q
  let c := 1/p-1/q
  have ha : 0≤a := one_div_nonneg.mpr hq0.le
  have hb : 0≤b := sub_nonneg.mpr (one_div_le_one_div_of_le hr0 hrr)
  have hc : 0≤c := sub_nonneg.mpr (one_div_le_one_div_of_le hp0 hpr)
  have hs : a+b+c=1 := by dsimp [a,b,c]; linarith
  let Kp := fun x y=>K x y^r
  let fp := fun y=>f y^p
  have hKp : Measurable (Function.uncurry Kp) := local_measurable_rpow hK r
  have hfp : Measurable fp := local_measurable_rpow hf p
  let A := localKernelAction μ Kp fp
  let M := ∫⁻ y,fp y ∂μ
  have hA : Measurable A := measurable_localKernelAction μ Kp hKp fp hfp
  have hPt (x : X) :
      (localKernelAction μ K f x)^q≤A x*(B^(b*q)*M^(c*q)) := by
    have hX : Measurable (Kp x) := hKp.comp (measurable_const.prodMk measurable_id)
    have hH := local_weighted_holder_three μ ha hb hc hs
      (fun y=>Kp x y*fp y) (Kp x) fp
      (hX.mul hfp).aemeasurable hX.aemeasurable hfp.aemeasurable
    have hEq : (fun y=>(Kp x y*fp y)^a*(Kp x y)^b*(fp y)^c)=
        (fun y=>K x y*f y) := by
      funext y
      exact local_kernel_young_factor hp0 hr0 hq0 hpr hrr (K x y) (f y)
    rw [hEq] at hH
    have hT : localKernelAction μ K f x≤A x^a*B^b*M^c :=
      hH.trans (by
        change A x^a*(∫⁻ y,Kp x y ∂μ)^b*M^c≤_
        gcongr
        exact hrow x)
    have hP := ENNReal.rpow_le_rpow hT hq0.le
    calc
      _≤(A x^a*B^b*M^c)^q := hP
      _=_ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
          ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
          ←ENNReal.rpow_mul,←ENNReal.rpow_mul,←ENNReal.rpow_mul]
        have haQ : a*q=1 := by dsimp [a]; exact one_div_mul_cancel hq0.ne'
        rw [haQ,ENNReal.rpow_one]
        ring
  have hF : (∫⁻ x,A x ∂μ)≤B*M := by
    change (∫⁻ x,∫⁻ y,Kp x y*fp y ∂μ ∂μ)≤B*M
    rw [lintegral_lintegral_swap (f:=fun x y=>Kp x y*fp y)
      ((hKp.mul (hfp.comp measurable_snd)).aemeasurable)]
    calc
      _=∫⁻ y,(∫⁻ x,Kp x y ∂μ)*fp y ∂μ := by
        congr 1
        funext y
        exact lintegral_mul_const _ (hKp.comp (measurable_id.prodMk measurable_const))
      _≤∫⁻ y,B*fp y ∂μ := lintegral_mono (fun y=>by gcongr; exact hcol y)
      _=B*M := lintegral_const_mul _ hfp
  calc
    _≤∫⁻ x,A x*(B^(b*q)*M^(c*q)) ∂μ := lintegral_mono hPt
    _=(∫⁻ x,A x ∂μ)*(B^(b*q)*M^(c*q)) := lintegral_mul_const _ hA
    _≤(B*M)*(B^(b*q)*M^(c*q)) := by gcongr
    _=(B*B^(b*q))*(M*M^(c*q)) := by ring
    _=B^(q/r)*M^(q/p) := by
      conv_lhs =>
        congr
        · congr
          · rw [←ENNReal.rpow_one B]
          · skip
        · congr
          · rw [←ENNReal.rpow_one M]
          · skip
      rw [
        ←ENNReal.rpow_add_of_nonneg _ _ (by norm_num : 0≤(1:ℝ)) (mul_nonneg hb hq0.le),
        ←ENNReal.rpow_add_of_nonneg _ _ (by norm_num : 0≤(1:ℝ)) (mul_nonneg hc hq0.le)]
      have hbQ : 1+b*q=q/r := by dsimp [b]; field_simp; ring
      have hcQ : 1+c*q=q/p := by dsimp [c]; field_simp; ring
      rw [hbQ,hcQ]

/-- The final row bound is the literal conjugate-exponent pointwise estimate,
not an essential-supremum surrogate. -/
theorem local_kernel_conjugate_bound (μ : Measure X)
    {p r : ℝ} (hp : 0<p) (hr : 0<r) (hrel : 1/r+1/p=1)
    (K : X→X→ℝ≥0∞) (hK : Measurable (Function.uncurry K))
    (B : ℝ≥0∞) (hrow : ∀ x, (∫⁻ y,K x y^r ∂μ)≤B)
    (f : X→ℝ≥0∞) (hf : Measurable f) (x : X) :
    localKernelAction μ K f x≤B^(1/r)*(∫⁻ y,f y^p ∂μ)^(1/p) := by
  have hm : Measurable (K x) := hK.comp (measurable_const.prodMk measurable_id)
  have hh := local_weighted_holder_two μ (one_div_nonneg.mpr hr.le) (one_div_nonneg.mpr hp.le)
      hrel (fun y=>K x y^r) (fun y=>f y^p)
      (local_measurable_rpow hm r).aemeasurable (local_measurable_rpow hf p).aemeasurable
  simp_rw [←ENNReal.rpow_mul,mul_one_div_cancel hr.ne',mul_one_div_cancel hp.ne',
    ENNReal.rpow_one] at hh
  exact hh.trans (by gcongr; exact hrow x)

end YauGap.Sampling
