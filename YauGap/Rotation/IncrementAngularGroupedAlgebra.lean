module
public import YauGap.Rotation.IncrementSelectedGroupedAlgebra
public import YauGap.Rotation.IncrementAngularHomogeneity
public import YauGap.Rotation.IncrementAngularMultiplierEnergy

@[expose] public noncomputable section
open Filter Set Function Finset
open scoped Topology BigOperators
namespace YauGap.Rotation

/-- Angular leading and signed-error terms retain the common b gain;
the regular tensor and weighted-gradient errors tend to zero. -/
theorem angularIncrement_grouped_algebra {ι:Type*}(I:ℕ→Finset ι)
    (σ:ℕ→ℝ)(hσ:∀i,0<σ i)(hσ0:Tendsto σ atTop (𝓝 0))
    {b K CG CJ CP CE:ℝ}(hb:0≤b)(hb1:b≤1)(hK:0≤K)(hCG:0≤CG)(hCJ:0≤CJ)(hCP:0≤CP)(hCE:0≤CE)
    (r:ℕ→ι→ℝ)(G L P D Q E A:ℕ→ι→ℝ)
    (hG:∀ᶠ i in atTop,∑j∈I i,G i j^2≤CG)
    (hJ:∀ᶠ i in atTop,∑j∈I i,L i j^2≤CJ)
    (hP:∀ᶠ i in atTop,∑j∈I i,(r i j*P i j)^2≤CP*(σ i)^2)
    (hD:Tendsto (fun i=>(∑j∈I i,(r i j*D i j)^2)/σ i) atTop (𝓝 0))
    (hQ:Tendsto (fun i=>(∑j∈I i,Q i j^2)/σ i) atTop (𝓝 0))
    (hE:∀ᶠ i in atTop,∑j∈I i,E i j^2≤CE*b*σ i)
    (hA:∀ᶠ i in atTop,∀j∈I i,
      A i j≤(K*(b*Real.sqrt (σ i)*G i j+Real.sqrt (σ i*b)*L i j+
        b*r i j*P i j+b*r i j*D i j+Q i j+E i j))^2):
    ∃ err:ℕ→ℝ,(∀i,0≤err i)∧Tendsto err atTop (𝓝 0)∧∀ᶠ i in atTop,
      (∑j∈I i,A i j)/σ i≤6*K^2*(CG+CJ+CE)*b+err i:=by
  let e i:=6*K^2*(b^2*CP*σ i+b^2*((∑j∈I i,(r i j*D i j)^2)/σ i)+
    (∑j∈I i,Q i j^2)/σ i)
  have he i:0≤e i:=by dsimp[e];have h:=hσ i;positivity
  have hT:Tendsto e atTop (𝓝 0):=by
    have hp:=hσ0.const_mul (b^2*CP)
    have hd:=hD.const_mul (b^2)
    simpa [e] using ((hp.add hd).add hQ).const_mul (6*K^2)
  refine ⟨e,he,hT,?_⟩
  filter_upwards [hG,hJ,hP,hE,hA] with i hiG hiJ hiP hiE hiA
  have hσi:=hσ i
  have hb2:b^2≤b:=by nlinarith only [mul_le_mul_of_nonneg_left hb1 hb]
  have hTerm(j:ι)(hj:j∈I i):
      A i j≤6*K^2*(b^2*σ i*(G i j)^2+σ i*b*(L i j)^2+
        b^2*(r i j*P i j)^2+b^2*(r i j*D i j)^2+(Q i j)^2+(E i j)^2):=by
    refine (hiA j hj).trans ?_
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (increment_six_sq _ _ _ _ _ _) (sq_nonneg K)).trans_eq ?_
    rw [show (b*Real.sqrt (σ i)*G i j)^2=b^2*σ i*(G i j)^2 by rw [mul_pow,mul_pow,Real.sq_sqrt hσi.le],
      show (Real.sqrt (σ i*b)*L i j)^2=σ i*b*(L i j)^2 by rw [mul_pow,Real.sq_sqrt (mul_nonneg hσi.le hb)]]
    ring
  have hS:=sum_le_sum (fun j hj => hTerm j hj)
  simp only [sum_add_distrib,←mul_sum] at hS
  apply (div_le_div_of_nonneg_right hS hσi.le).trans
  have hhG:=mul_le_mul_of_nonneg_left hiG (show 0≤b^2*σ i by positivity)
  have hhJ:=mul_le_mul_of_nonneg_left hiJ (mul_nonneg hσi.le hb)
  have hhP:=mul_le_mul_of_nonneg_left hiP (sq_nonneg b)
  have hGG:b^2*σ i*CG≤b*σ i*CG:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb2 hσi.le) hCG
  calc
    _≤6*K^2*(b*σ i*CG+σ i*b*CJ+b^2*(CP*σ i^2)+
        b^2*(∑j∈I i,(r i j*D i j)^2)+(∑j∈I i,Q i j^2)+CE*b*σ i)/σ i:=by
      apply div_le_div_of_nonneg_right _ hσi.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [hhG,hhJ,hhP,hGG,hiE]
    _=_:=by unfold e;field_simp [hσi.ne'] <;> ring
end YauGap.Rotation
