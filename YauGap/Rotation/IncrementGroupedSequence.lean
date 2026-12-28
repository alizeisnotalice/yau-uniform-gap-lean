module
public import YauGap.Rotation.IncrementGroupedBudget

@[expose] public noncomputable section
open Filter Set Function MeasureTheory
open scoped Topology BigOperators
namespace YauGap.Rotation

variable {ι:Type*}

/-- Original scale ordering: first fix b and the finite profile family, then
take the sequence limit. All derivative/profile-dependent errors stay in a
single genuine little-o term; the leading coefficient depends only on the
uniform squared-list / cutoff budgets. -/
theorem increment_grouped_sequence
    (I:ℕ→Finset ι)(σ:ℕ→ℝ)(hσ:∀i,0<σ i)(hσ0:Tendsto σ atTop (𝓝 0))
    {b K CJ CG CV:ℝ}(hb:0≤b)(hb1:b≤1)(hK:0≤K)(hCJ:0≤CJ)(hCG:0≤CG)(hCV:0≤CV)
    (J G V X E Z W:ℕ→ι→ℝ)
    (hJ:∀ᶠ i in atTop,∑j∈I i,J i j^2≤CJ)
    (hG:∀ᶠ i in atTop,∑j∈I i,G i j^2≤CG)
    (hV:∀ᶠ i in atTop,∑j∈I i,V i j≤CV)
    (hX:Tendsto (fun i=>(∑j∈I i,X i j^2)/σ i) atTop (𝓝 0))
    (hE:Tendsto (fun i=>(∑j∈I i,E i j^2)/σ i) atTop (𝓝 0))
    (hZ:Tendsto (fun i=>(∑j∈I i,Z i j^2)/σ i) atTop (𝓝 0))
    (hBudget:∀ᶠ i in atTop,(∑j∈I i,W i j^2)≤8*K^2*(
      b*σ i*(∑j∈I i,J i j^2)+(1+K)*b^2*σ i*(∑j∈I i,G i j^2)+
      K*b^2*(σ i)^2*(∑j∈I i,V i j)+(∑j∈I i,X i j^2)+(∑j∈I i,E i j^2)+
      (1+K*b^2)*(∑j∈I i,Z i j^2))):
    ∃ err:ℕ→ℝ,(∀i,0≤err i)∧Tendsto err atTop (𝓝 0)∧
      ∀ᶠ i in atTop,(∑j∈I i,W i j^2)≤
        (8*K^2*(CJ+(1+K)*CG)*b+err i)*σ i:=by
  let err:=fun i=>8*K^2*(K*b^2*σ i*CV+(∑j∈I i,X i j^2)/σ i+
    (∑j∈I i,E i j^2)/σ i+(1+K*b^2)*(∑j∈I i,Z i j^2)/σ i)
  have hErr:∀i,0≤err i:=by
    intro i
    unfold err
    have hi := hσ i
    positivity
  have hErr0:Tendsto err atTop (𝓝 0):=by
    have h: Tendsto (fun i=>K*b^2*σ i*CV) atTop (𝓝 0):=by
      simpa using ((hσ0.const_mul (K*b^2)).mul_const CV)
    have hZ':Tendsto (fun i=>(1+K*b^2)*(∑j∈I i,Z i j^2)/σ i) atTop (𝓝 0):=by
      simpa [mul_div_assoc] using hZ.const_mul (1+K*b^2)
    have ht:=(((h.add hX).add hE).add hZ').const_mul (8*K^2)
    simpa [err] using ht
  refine ⟨err,hErr,hErr0,?_⟩
  filter_upwards [hJ,hG,hV,hBudget] with i hj hg hv hBu
  have hi := hσ i
  have hbSq:b^2≤b:=by nlinarith [mul_le_mul_of_nonneg_left hb1 hb]
  calc
    _≤8*K^2*(b*σ i*CJ+(1+K)*b^2*σ i*CG+K*b^2*(σ i)^2*CV+
      (∑j∈I i,X i j^2)+(∑j∈I i,E i j^2)+(1+K*b^2)*(∑j∈I i,Z i j^2)):=by
      refine hBu.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hj (by positivity)) (mul_le_mul_of_nonneg_left hg (by positivity)))
        (mul_le_mul_of_nonneg_left hv (by positivity))) le_rfl) le_rfl) le_rfl
    _≤8*K^2*(b*σ i*CJ+(1+K)*b*σ i*CG+K*b^2*(σ i)^2*CV+
      (∑j∈I i,X i j^2)+(∑j∈I i,E i j^2)+(1+K*b^2)*(∑j∈I i,Z i j^2)):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hB:(1+K)*b^2*σ i*CG≤(1+K)*b*σ i*CG:=by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbSq (by positivity)) (hσ i).le) hCG
      linarith
    _=_:=by
      unfold err
      field_simp [(hσ i).ne'] <;> ring

end YauGap.Rotation
