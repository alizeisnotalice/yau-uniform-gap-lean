module
public import YauGap.Rotation.ProjectedGradientRegularBallBudget
public import YauGap.Rotation.ProjectedGradientRegularPhysical

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation
open Geometry Harmonic Hodge Separation Sampling

theorem projectedRegular_sq_add (a b:ℝ≥0∞) : (a+b)^2≤2*(a^2+b^2) := by
  by_cases hA:a=⊤
  · simp [hA]
  by_cases hB:b=⊤
  · simp [hB]
  rw [←ENNReal.ofReal_toReal hA,←ENNReal.ofReal_toReal hB,←ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_pow ENNReal.toReal_nonneg,←ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a.toReal-b.toReal)])

theorem projectedRegular_sq_six (a b c d e f:ℝ≥0∞) :
    (a+b+c+d+e+f)^2≤8*(a^2+b^2+c^2+d^2+e^2+f^2) := by
  rw [show a+b+c+d+e+f=(a+b+c)+(d+e+f) by ac_rfl]
  refine (projectedRegular_sq_add _ _).trans ?_
  have h1:(a+b+c)^2≤4*(a^2+b^2+c^2):=by
    calc
      _≤2*((a+b)^2+c^2):=projectedRegular_sq_add _ _
      _≤2*(2*(a^2+b^2)+c^2):=by gcongr;exact projectedRegular_sq_add _ _
      _≤2*(2*(a^2+b^2)+2*c^2):=by gcongr;exact le_mul_of_one_le_left' (by norm_num)
      _=_:=by ring
  have h2:(d+e+f)^2≤4*(d^2+e^2+f^2):=by
    calc
      _≤2*((d+e)^2+f^2):=projectedRegular_sq_add _ _
      _≤2*(2*(d^2+e^2)+f^2):=by gcongr;exact projectedRegular_sq_add _ _
      _≤2*(2*(d^2+e^2)+2*f^2):=by gcongr;exact le_mul_of_one_le_left' (by norm_num)
      _=_:=by ring
  calc
    _≤2*(4*(a^2+b^2+c^2)+4*(d^2+e^2+f^2)):=by gcongr
    _=_:=by ring

variable {X:Type*}[PseudoMetricSpace X][SecondCountableTopology X][MeasurableSpace X][BorelSpace X]

theorem projectedRegular_ballRaw_const_mul (τ ν:Measure X) [SFinite τ][SFinite ν]
    (h:ℝ) (C:ℝ≥0∞) (F:X→X→ℝ≥0∞) (hF:Measurable (Function.uncurry F)) :
    projectedRegular_ballRaw τ ν h (fun y x=>C*F y x)=C*projectedRegular_ballRaw τ ν h F := by
  have hMeas : Measurable (fun y=>∫⁻ x in ball y h,F y x∂ν) := by
    let J:=fun p:X×X=>if dist p.2 p.1<h then F p.1 p.2 else 0
    have hJ:Measurable J:=hF.ite (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const) measurable_const
    have he(y:X):(∫⁻ x in ball y h,F y x∂ν)=∫⁻ x,J (y,x)∂ν:=by
      rw [←lintegral_indicator measurableSet_ball]
      apply lintegral_congr
      intro x
      by_cases hx:x∈ball y h <;> simp [J,mem_ball] at * <;> simp [hx]
    simp_rw [he]
    exact hJ.lintegral_prod_right'
  unfold projectedRegular_ballRaw
  have he(y:X):(∫⁻ x in ball y h,C*F y x∂ν)=C*(∫⁻ x in ball y h,F y x∂ν):=
    lintegral_const_mul _ (hF.comp (measurable_const.prodMk measurable_id))
  simp_rw [he]
  exact lintegral_const_mul _ hMeas

theorem projectedRegular_ballRaw_finset_sum {ι:Type*} (τ ν:Measure X) [SFinite τ][SFinite ν]
    (h:ℝ) (I:Finset ι) (F:ι→X→X→ℝ≥0∞)
    (hF:∀i,Measurable (Function.uncurry (F i))) :
    projectedRegular_ballRaw τ ν h (fun y x=>∑ i∈I,F i y x)=∑ i∈I,projectedRegular_ballRaw τ ν h (F i) := by
  classical
  induction I using Finset.induction_on with
  | empty=>simp [projectedRegular_ballRaw]
  | @insert i I hi ih=>
    simp_rw [Finset.sum_insert hi]
    rw [projectedRegular_ballRaw_add τ ν h (F i) (fun y x=>∑ j∈I,F j y x) (hF i) ?_,ih]
    exact Finset.measurable_sum I (fun j _=>hF j)

theorem projectedRegular_ballRaw_from_ae_sum {ι:Type*} (τ ν:Measure X) [SFinite τ][SFinite ν]
    (h:ℝ) (I:Finset ι) (F:ι→X→X→ℝ≥0∞) (E:X→X→ℝ≥0∞) (C:ℝ≥0∞)
    (hF:∀i,Measurable (Function.uncurry (F i)))
    (hE:∀ᵐ y∂τ,∀ᵐ x∂ν.restrict (ball y h),E y x≤C*(∑ i∈I,F i y x)) :
    projectedRegular_ballRaw τ ν h E≤C*(∑ i∈I,projectedRegular_ballRaw τ ν h (F i)) := by
  calc
    _≤projectedRegular_ballRaw τ ν h (fun y x=>C*(∑ i∈I,F i y x)):=by
      unfold projectedRegular_ballRaw
      apply lintegral_mono_ae
      filter_upwards [hE] with y hy
      exact lintegral_mono_ae hy
    _=_:=by
      have hm:Measurable (Function.uncurry (fun (y x:X)=>∑ i∈I,F i y x)):=Finset.measurable_sum I (fun j _=>hF j)
      rw [projectedRegular_ballRaw_const_mul τ ν h C _ hm,
        projectedRegular_ballRaw_finset_sum τ ν h I F hF]

end YauGap.Rotation
