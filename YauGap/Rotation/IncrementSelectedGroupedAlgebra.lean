module
public import YauGap.Rotation.IncrementSelectedFixedPhysical
public import YauGap.Rotation.IncrementActualHaarBound

@[expose] public noncomputable section
open Filter Set Function Finset
open scoped Topology BigOperators
namespace YauGap.Rotation

theorem increment_six_sq (a b c d e f:ℝ):
    (a+b+c+d+e+f)^2≤6*(a^2+b^2+c^2+d^2+e^2+f^2):=by
  nlinarith only [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),sq_nonneg (a-e),sq_nonneg (a-f),
    sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (b-e),sq_nonneg (b-f),sq_nonneg (c-d),sq_nonneg (c-e),
    sq_nonneg (c-f),sq_nonneg (d-e),sq_nonneg (d-f),sq_nonneg (e-f)]

/-- The actual six physical score terms of the selected fixed-rotation
estimate. All terms except the list-independent source/gradient leading
coefficient go into a true little-o after fixing b and the profile list. -/
theorem increment_selected_grouped_algebra {ι α:Type*}(I:ℕ→Finset ι)(J:Finset α)
    (σ:ℕ→ℝ)(hσ:∀i,0<σ i)(hσ0:Tendsto σ atTop (𝓝 0))
    {b K CG CJ CP:ℝ}(hb:0≤b)(hb1:b≤1)(hK:0≤K)(hCG:0≤CG)(hCJ:0≤CJ)(hCP:0≤CP)
    (r:ℕ→ι→ℝ)(G L P D Q E A:ℕ→ι→α→ℝ)
    (hG:∀ᶠ i in atTop,∑j∈I i,∑m∈J,G i j m^2≤CG)
    (hJ:∀ᶠ i in atTop,∑j∈I i,∑m∈J,L i j m^2≤CJ)
    (hP:∀ᶠ i in atTop,∑j∈I i,∑m∈J,(r i j*P i j m)^2≤CP*(σ i)^2)
    (hD:Tendsto (fun i=>(∑j∈I i,∑m∈J,(r i j*D i j m)^2)/σ i) atTop (𝓝 0))
    (hQ:Tendsto (fun i=>(∑j∈I i,∑m∈J,Q i j m^2)/σ i) atTop (𝓝 0))
    (hE:Tendsto (fun i=>(∑j∈I i,∑m∈J,E i j m^2)/σ i) atTop (𝓝 0))
    (hA:∀ᶠ i in atTop,∀j∈I i,∀m∈J,
      A i j m≤(K*(b*Real.sqrt (σ i)*G i j m +Real.sqrt (σ i*b)*L i j m+
        b*r i j*P i j m+b*r i j*D i j m+Q i j m+E i j m))^2):
    ∃ err:ℕ→ℝ,(∀i,0≤err i)∧Tendsto err atTop (𝓝 0)∧∀ᶠ i in atTop,
      (∑j∈I i,∑m∈J,A i j m)/σ i≤6*K^2*(CG+CJ)*b+err i:=by
  let e i:=6*K^2*(b^2*CP*σ i+b^2*((∑j∈I i,∑m∈J,(r i j*D i j m)^2)/σ i)+
    (∑j∈I i,∑m∈J,Q i j m^2)/σ i+(∑j∈I i,∑m∈J,E i j m^2)/σ i)
  have he i:0≤e i:=by dsimp[e];have h:=hσ i;positivity
  have hT:Tendsto e atTop (𝓝 0):=by
    have hp:=hσ0.const_mul (b^2*CP)
    have hd:=hD.const_mul (b^2)
    simpa [e] using (((hp.add hd).add hQ).add hE).const_mul (6*K^2)
  refine ⟨e,he,hT,?_⟩
  filter_upwards [hG,hJ,hP,hA] with i hiG hiJ hiP hiA
  have hσi:=hσ i
  have hb2:b^2≤b:=by nlinarith only [mul_le_mul_of_nonneg_left hb1 hb]
  have hTerm(j:ι)(hj:j∈I i)(m:α)(hm:m∈J):
      A i j m≤6*K^2*(b^2*σ i*(G i j m)^2+σ i*b*(L i j m)^2+
        b^2*(r i j*P i j m)^2+b^2*(r i j*D i j m)^2+(Q i j m)^2+(E i j m)^2):=by
    refine (hiA j hj m hm).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (increment_six_sq _ _ _ _ _ _) (sq_nonneg K)).trans_eq ?_
    rw [show (b*Real.sqrt (σ i)*G i j m)^2=b^2*σ i*(G i j m)^2 by rw [mul_pow,mul_pow,Real.sq_sqrt hσi.le],
      show (Real.sqrt (σ i*b)*L i j m)^2=σ i*b*(L i j m)^2 by rw [mul_pow,Real.sq_sqrt (mul_nonneg hσi.le hb)]]
    ring
  have hS:=sum_le_sum (fun j hj => sum_le_sum (fun m hm=>hTerm j hj m hm))
  simp only [sum_add_distrib,←mul_sum] at hS
  apply (div_le_div_of_nonneg_right hS hσi.le).trans
  have hhG:=mul_le_mul_of_nonneg_left hiG (show 0≤b^2*σ i by positivity)
  have hhJ:=mul_le_mul_of_nonneg_left hiJ (mul_nonneg hσi.le hb)
  have hhP:=mul_le_mul_of_nonneg_left hiP (sq_nonneg b)
  have hGG:b^2*σ i*CG≤b*σ i*CG:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb2 hσi.le) hCG
  calc
    _≤6*K^2*(b*σ i*CG+σ i*b*CJ+b^2*(CP*σ i^2)+
        b^2*(∑j∈I i,∑m∈J,(r i j*D i j m)^2)+(∑j∈I i,∑m∈J,Q i j m^2)+
        (∑j∈I i,∑m∈J,E i j m^2))/σ i:=by
      apply div_le_div_of_nonneg_right _ hσi.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hhG,hhJ,hhP,hGG]
    _=_:=by
      unfold e
      field_simp [hσi.ne'] <;> ring

end YauGap.Rotation
