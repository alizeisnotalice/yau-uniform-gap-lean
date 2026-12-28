module
public import YauGap.Rotation.ProfileTangentialDualLipTraceFamily

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure Real
open scoped ContDiff ENNReal Topology InnerProductSpace NNReal Classical
namespace YauGap.Rotation
open Geometry Hodge YauGap.Limit YauGap.Sampling YauGap.Harmonic YauGap.Separation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Complete second-line profile estimate in norm form. Its two
independent inputs are the verified tangent leading estimate and the
sum of the true normal angular row bounds. The output is the global
actual trace gradient on the physical surface, not a projected
surrogate or restricted norm. -/
theorem profileLipTraceGradient_sequence_bound (hn:2≤n)
    (M:ℕ→Set V)(hM:∀i,Hypersurface (M i))
    (c:ℕ→YauGap.Separation.Round n→Bool)(hc:∀i,YauGap.Separation.GlobalSides (YauGap.Separation.wall (M i)) (c i))
    (d σ:ℕ→ℝ)(hd:∀i,0<d i)(hσ:∀i,0<σ i)
    {ι jι:Type}(I:ℕ→Finset ι)(J:Finset jι)
    (U O:ℕ→ι→Set V)(hU:∀i r,MeasurableSet (U i r))(hO:∀i r,MeasurableSet (O i r))
    (t weight:ℕ→ι→ℝ)(ht:∀i r,0<t i r)(htπ:∀i r,t i r≤Real.pi/2)(hw:∀i r,0<weight i r)
    (κ C D:ℕ→ι→ℝ)(hκ:∀i r,0≤κ i r)(hC:∀i r,0≤C i r)(hD:∀i r,0≤D i r)
    (k:ℕ→ι→ℝ→ℝ)
    (hI:∀i r,IntegrableOn (fun a=>k i r a*(weight i r*Real.sin a^n)) (Icc 0 (t i r)))
    (hK:∀i r l,l∈Ioo 0 (t i r)→|radialCompactGreen n (weight i r) (t i r) (k i r) l|≤D i r*l^(1-(n:ℝ)))
    (χ:ℕ→ι→V→ℝ)(f:ℕ→V→ℝ)(L:ℕ→ι→ℝ≥0)(hχ:∀i r,LipschitzOnWith (L i r) (χ i r) (unitSphere n))(hχm:∀i r,Measurable (χ i r))(hχ0:∀i r y,0≤χ i r y)(hf:∀i,ContDiff ℝ ∞ (f i))
    (Φ:ℕ→ι→jι→ℝ→ℝ)(hΦ:∀i r m,ContDiff ℝ ∞ (Φ i r m))
    (hSupp:∀i r y,y∈M i→y∉U i r→χ i r y=0)
    (hSep:∀i r x,x∈M i→x∉O i r→∀y∈M i,y∈U i r→t i r≤dist x y)
    (hRow:∀i r x s,0<s→s≤2*t i r→((ENNReal.ofReal (d i)•surfaceMeasure (M i)).restrict (U i r)) (ball x s)≤ENNReal.ofReal (κ i r*s^n))
    (hCol:∀i r y s,0<s→s≤2*t i r→((ENNReal.ofReal (d i)•surfaceMeasure (M i)).restrict (O i r)) (ball y s)≤ENNReal.ofReal (C i r*s^n))
    (B:ℕ→ι→ℝ)(hB:∀i r,0≤B i r)
    (hN:∀i r,r∈I i→(∫⁻ y,ENNReal.ofReal (∑m∈J,‖d i•profileNormalPhysical (M i) (c i) (weight i r) (t i r) (k i r)
      (fun x=>χ i r x*Φ i r m (f i x)) y‖^2)
      ∂(ENNReal.ofReal (d i)•surfaceMeasure (M i)).restrict (O i r))≤ENNReal.ofReal (B i r))
    {b CT CN:ℝ}(hb:0≤b)(hCT:0≤CT)(hCN:0≤CN)
    (eT eN:ℕ→ℝ)(heT0:∀i,0≤eT i)(heN0:∀i,0≤eN i)
    (heT:Tendsto eT atTop (𝓝 0))(heN:Tendsto eN atTop (𝓝 0))
    (hTsum:∀i,(∑r∈I i,∑m∈J,∫ x,‖d i•actualCompactLipTangent (M i) (weight i r) (t i r) (k i r)
      (fun y=>χ i r y*Φ i r m (f i y)) (intrinsicTraceGradient (M i) (fun y=>χ i r y*Φ i r m (f i y))) x‖^2∂(ENNReal.ofReal (d i)•surfaceMeasure (M i)).restrict (O i r))≤
      (CT*b^2+eT i)*(σ i)^2)
    (hNsum:∀i,(∑r∈I i,B i r)≤(CN*b^2+eN i)*(σ i)^2):
    ∃ e:ℕ→ℝ,(∀i,0≤e i)∧Tendsto e atTop (𝓝 0)∧∀i,
      Real.sqrt (∑r∈I i,∑m∈J,∫ x,‖d i•actualCompactLipTrace (M i) (c i) (weight i r) (t i r) (k i r)
      (fun y=>χ i r y*Φ i r m (f i y)) (intrinsicTraceGradient (M i) (fun y=>χ i r y*Φ i r m (f i y))) x‖^2∂(ENNReal.ofReal (d i)•surfaceMeasure (M i)))≤
      (Real.sqrt (2*(CT+CN))*b+e i)*σ i:=by
  let e(i:ℕ):ℝ:=Real.sqrt (2*(eT i+eN i))
  have hE:Tendsto e atTop (𝓝 0):=by
    have hh:=((heT.add heN).const_mul 2)
    have hh':Tendsto (fun i=>2*(eT i+eN i)) atTop (𝓝 (0:ℝ)):=by simpa only [add_zero,mul_zero] using hh
    have hC:=Real.continuous_sqrt.continuousAt.tendsto.comp hh'
    change Tendsto e atTop (𝓝 (Real.sqrt 0)) at hC
    rwa [Real.sqrt_zero] at hC
  refine ⟨e,fun i=>Real.sqrt_nonneg _,hE,?_⟩
  intro i
  let L(r:ι):ℝ:=∑m∈J,∫ x,‖d i•actualCompactLipTrace (M i) (c i) (weight i r) (t i r) (k i r)
      (fun y=>χ i r y*Φ i r m (f i y)) (intrinsicTraceGradient (M i) (fun y=>χ i r y*Φ i r m (f i y))) x‖^2∂(ENNReal.ofReal (d i)•surfaceMeasure (M i))
  let T(r:ι):ℝ:=∑m∈J,∫ x,‖d i•actualCompactLipTangent (M i) (weight i r) (t i r) (k i r)
      (fun y=>χ i r y*Φ i r m (f i y)) (intrinsicTraceGradient (M i) (fun y=>χ i r y*Φ i r m (f i y))) x‖^2∂(ENNReal.ofReal (d i)•surfaceMeasure (M i)).restrict (O i r)
  have hPer (r:ι)(hr:r∈I i):L r≤2*T r+2*B i r:=
    (profileLipTraceGradient_list_bound (hM i) hn (hc i) (hd i) (hw i r) (ht i r) (htπ i r)
      (hD i r) (hκ i r) (hC i r) (hI i r) (hK i r) (χ i r) (f i) (hχ i r) (hχm i r) (hχ0 i r) (hf i) J (Φ i r) (hΦ i r)
      (hU i r) (hO i r) (hSupp i r) (hSep i r) (hRow i r) (hCol i r) (hB i r) (hN i r hr)).2
  have hSum:(∑r∈I i,L r)≤∑r∈I i,(2*T r+2*B i r):=Finset.sum_le_sum hPer
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at hSum
  have hT:(∑r∈I i,T r)≤(CT*b^2+eT i)*(σ i)^2:=hTsum i
  have hAll:(∑r∈I i,L r)≤(2*(CT+CN)*b^2+2*(eT i+eN i))*(σ i)^2:=
    hSum.trans ((add_le_add (mul_le_mul_of_nonneg_left hT (by norm_num : 0≤(2:ℝ)))
      (mul_le_mul_of_nonneg_left (hNsum i) (by norm_num : 0≤(2:ℝ)))).trans_eq (by ring))
  change Real.sqrt (∑r∈I i,L r)≤_
  refine (Real.sqrt_le_sqrt hAll).trans ?_
  have hSum0:0≤2*(CT+CN)*b^2+2*(eT i+eN i):=add_nonneg (by positivity) (mul_nonneg (by norm_num) (add_nonneg (heT0 i) (heN0 i)))
  rw [Real.sqrt_mul hSum0,Real.sqrt_sq (hσ i).le]
  apply mul_le_mul_of_nonneg_right _ (hσ i).le
  have hX:0≤2*(CT+CN)*b^2:=by positivity
  have hY:0≤2*(eT i+eN i):=mul_nonneg (by norm_num) (add_nonneg (heT0 i) (heN0 i))
  have hh:Real.sqrt (2*(CT+CN)*b^2+2*(eT i+eN i))≤
        Real.sqrt (2*(CT+CN)*b^2)+Real.sqrt (2*(eT i+eN i)):=by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity,?_⟩
    nlinarith [Real.sq_sqrt hX,Real.sq_sqrt hY,mul_nonneg (Real.sqrt_nonneg (2*(CT+CN)*b^2)) (Real.sqrt_nonneg (2*(eT i+eN i)))]
  rw [Real.sqrt_mul (by positivity : 0≤2*(CT+CN)),Real.sqrt_sq hb] at hh
  exact hh

end YauGap.Rotation
