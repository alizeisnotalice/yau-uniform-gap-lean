module

public import YauGap.Limit.LowRegionMixing

@[expose] public noncomputable section

open scoped ENNReal Topology BigOperators ContDiff Classical
open Filter MeasureTheory Metric Set
namespace YauGap.Limit
open Harmonic

/-- Markov's inequality in real finite-measure mass with explicit
integrable nonnegative majorant and measurable tested set. -/
theorem measureReal_le_integral_div {X:Type*}[MeasurableSpace X]
    (μ:Measure X)[IsFiniteMeasure μ]{A B:Set X}(hA:MeasurableSet A)(hAB:A⊆B)
    {g:X→ℝ}(hg:IntegrableOn g B μ)(hg0:∀ x,0≤g x){t:ℝ}(ht:0<t)
    (hLower:∀x∈A,t≤g x):μ.real A≤(∫ x in B,g x∂μ)/t:=by
  apply (le_div_iff₀ ht).2
  calc
    _=∫ x in A,t∂μ:=by simp[integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
    _≤∫ x in A,g x∂μ:=setIntegral_mono_on (integrable_const _) (hg.mono_set hAB) hA hLower
    _≤_:=setIntegral_mono_set hg (Eventually.of_forall hg0) (Eventually.of_forall fun _ hx=>hAB hx)

/-- The selected central amplitude is preserved by L² closeness to the
filtered trace and by a finite positive-tail bound of its genuine
majorant H. The retained positive center band has a lower mass,
uniformly before all surfaces, without bounding total μ. -/
theorem exists_center_band_mass {n:ℕ}(P:PhysicalNormalSequence n)
    (h H:ℕ→E (n+2)→ℝ) (hh:∀i,ContDiff ℝ ∞ (h i))(hHm:∀i,Measurable (H i))
    {q W:ℝ}(hq:0<q)(hW:0≤W)
    (hMass:∀ᶠ i in atTop,q≤(P.area i).real {x∈P.M i|h i x∈Icc (1:ℝ) 2})
    (hClose:Tendsto (fun i=>∫ x,(P.f i x-h i x)^2∂P.area i) atTop (𝓝 0))
    (hTail:∀ᶠ i in atTop,(∫ x in {x|1/4≤ |H i x|},|H i x|^(3/2:ℝ)∂P.area i)≤W)
    (hHint:∀i,Integrable (fun x=>|H i x|^(3/2:ℝ)) (P.area i)):
    ∃K:ℝ,0<K∧∀ᶠ i in atTop,q/2≤(P.area i).real
      {x∈P.M i|P.f i x∈Icc (3/4:ℝ) (9/4)∧H i x≤K}:=by
  let K:=4*(W+1)/q+1
  have hK:0<K:=by dsimp[K];positivity
  have hK1:1≤K:=by
    dsimp[K]
    have H':0≤4*(W+1)/q:=by positivity
    linarith
  refine ⟨K,hK,?_⟩
  filter_upwards[hMass,hTail,(hClose.eventually_lt_const (show 0<q/64 by linarith))] with i hm ht he
  let μ:=P.area i
  letI:IsFiniteMeasure μ:=P.area_finite i
  let A:={x∈P.M i|h i x∈Icc (1:ℝ) 2}
  let C:={x∈P.M i|P.f i x∈Icc (3/4:ℝ) (9/4)∧H i x≤K}
  let B:={x:E (n+2)|1/4 < |P.f i x-h i x|}
  let D:={x:E (n+2)|K < H i x}
  have hFInt:Integrable (fun x=>(P.f i x-h i x)^2) μ:=
    (surface_integrable_of_continuousOn (P.hM i) (((P.hf i).continuous.sub
      (hh i).continuous).pow 2).continuousOn).smul_measure ENNReal.ofReal_ne_top
  have hB:MeasurableSet B:=measurableSet_lt measurable_const
    (((P.hf i).continuous.sub (hh i).continuous).abs.measurable)
  have hD:MeasurableSet D:=measurableSet_lt measurable_const (hHm i)
  have hBm:μ.real B≤q/4:=by
    have h:=measureReal_le_integral_div μ hB (subset_univ B)
      hFInt.integrableOn (fun x=>sq_nonneg _) (show (0:ℝ)<1/16 by norm_num)
      (fun x hx=>by
        have hh':(1/4:ℝ)< |P.f i x-h i x|:=hx
        nlinarith[sq_abs (P.f i x-h i x),mul_nonneg (sub_nonneg.mpr hh'.le)
          (show 0≤ |P.f i x-h i x|+(1/4:ℝ) by positivity)])
    rw[setIntegral_univ] at h
    exact h.trans (by linarith)
  have hDm:μ.real D≤q/4:=by
    have hSub:D⊆{x:E (n+2)|1/4≤ |H i x|}:=by
      intro x hx
      have hx':K<H i x:=hx
      rw[mem_setOf_eq,abs_of_pos (hK.trans hx')]
      linarith
    have h:=measureReal_le_integral_div μ hD hSub (hHint i).integrableOn
      (fun _=>Real.rpow_nonneg (abs_nonneg _) _) hK (fun x hx=>?_ )
    · refine h.trans ((div_le_div_of_nonneg_right ht hK.le).trans ?_)
      apply (div_le_iff₀ hK).2
      dsimp[K]
      field_simp[hq.ne']
      nlinarith
    · have hx':K<H i x:=hx
      rw[abs_of_pos (hK.trans hx')]
      have hPow:H i x≤(H i x)^(3/2:ℝ):=by
        nth_rw 1 [←Real.rpow_one (H i x)]
        exact Real.rpow_le_rpow_of_exponent_le (hK1.trans hx'.le) (by norm_num)
      exact hx'.le.trans hPow
  have hCov:A⊆C∪B∪D:=by
    intro x hx
    by_cases hdx:x∈D
    · exact Or.inr hdx
    by_cases hbx:x∈B
    · exact Or.inl (Or.inr hbx)
    have hV:|P.f i x-h i x|≤(1/4:ℝ):=le_of_not_gt hbx
    obtain ⟨hLo,hHi⟩:=abs_le.mp hV
    have hhx:h i x∈Icc (1:ℝ) 2:=hx.2
    exact Or.inl (Or.inl ⟨hx.1,⟨⟨by linarith[hhx.1],by linarith[hhx.2]⟩,le_of_not_gt hdx⟩⟩)
  have hSum:μ.real A≤μ.real C+μ.real B+μ.real D:=
    (measureReal_mono hCov (measure_ne_top μ _)).trans ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) le_rfl))
  change q≤μ.real A at hm
  change q/2≤μ.real C
  linarith

end YauGap.Limit
