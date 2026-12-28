module
public import YauGap.Limit.ActualMajorantComparison

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent YauGap.Normal YauGap.Frequency

variable {n:ℕ}

theorem tailPower_add_le (c x y:ℝ):
    tailPower c (x+y)≤(2:ℝ)^(3/2:ℝ)*(tailPower (c/2) x+tailPower (c/2) y):=by
  simpa only[sub_neg_eq_add,show tailPower (c/2) (-y)=tailPower (c/2) y by simp[tailPower,abs_neg]]
    using tailPower_sub_le c x (-y)

theorem physicalTailMoment_add_le {M:Set (E (n+2))}(hM:Hypersurface M)
    (x y:ScalarL2 M)(c:ℝ):
    physicalTailMoment (surfaceMeasure M) c (x+y:ScalarL2 M)≤
      (2:ℝ)^(3/2:ℝ)*(physicalTailMoment (surfaceMeasure M) (c/2) x+
        physicalTailMoment (surfaceMeasure M) (c/2) y):=by
  unfold physicalTailMoment
  have hI:Integrable (fun q=>tailPower (c/2) (x q)+tailPower (c/2) (y q)) (surfaceMeasure M):=
    (tailPower_integrable hM x _).add (tailPower_integrable hM y _)
  rw[←integral_add (tailPower_integrable hM x _) (tailPower_integrable hM y _),←integral_const_mul]
  apply integral_mono_ae (tailPower_integrable hM (x+y) c) (hI.const_mul _)
  filter_upwards[Lp.coeFn_add x y] with q hq
  rw[hq,Pi.add_apply]
  exact tailPower_add_le _ _ _

theorem uniformPhysicalTail_add (M:ℕ→Set (E (n+2)))(hM:∀i,Hypersurface (M i))
    (κ:ℕ→ℝ)(hκ:∀i,0≤κ i)(x y:∀i,ScalarL2 (M i))
    (hx:UniformPhysicalTail M κ x)(hy:UniformPhysicalTail M κ y):
    UniformPhysicalTail M κ (fun i=>x i+y i):=by
  intro c hc
  obtain ⟨X,hX,hx'⟩:=hx (c/2) (by positivity)
  obtain ⟨Y,hY,hy'⟩:=hy (c/2) (by positivity)
  refine ⟨(2:ℝ)^(3/2:ℝ)*(X+Y),by positivity,fun i=>?_⟩
  change physicalTailMoment (ENNReal.ofReal (κ i)•surfaceMeasure (M i)) c (x i+y i:ScalarL2 (M i))≤_
  rw[physicalTailMoment_scaled_measure _ (hκ i)]
  have hA:=hx' i
  have hB:=hy' i
  rw[physicalTailMoment_scaled_measure _ (hκ i)] at hA hB
  calc
    _≤κ i*((2:ℝ)^(3/2:ℝ)*(physicalTailMoment (surfaceMeasure (M i)) (c/2) (x i)+
      physicalTailMoment (surfaceMeasure (M i)) (c/2) (y i))) :=
        mul_le_mul_of_nonneg_left (physicalTailMoment_add_le (hM i) (x i) (y i) c) (hκ i)
    _=(2:ℝ)^(3/2:ℝ)*(κ i*physicalTailMoment (surfaceMeasure (M i)) (c/2) (x i)+
      κ i*physicalTailMoment (surfaceMeasure (M i)) (c/2) (y i)):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)

theorem uniformPhysicalTail_sum {ι:Type*} (S:Finset ι)
    (M:ℕ→Set (E (n+2)))(hM:∀i,Hypersurface (M i))(κ:ℕ→ℝ)(hκ:∀i,0≤κ i)
    (x:ι→∀i,ScalarL2 (M i))(hx:∀j∈S,UniformPhysicalTail M κ (x j)):
    UniformPhysicalTail M κ (fun i=>∑j∈S,x j i):=by
  classical
  induction S using Finset.induction_on with
  | empty=>
    intro c hc
    refine ⟨1,by norm_num,fun i=>?_⟩
    simp only[Finset.sum_empty]
    have hZ:physicalTailMoment (surfaceMeasure (M i)) c (0:ScalarL2 (M i))=0:=by
      unfold physicalTailMoment
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards[Lp.coeFn_zero ℝ 2 (surfaceMeasure (M i))] with q hq
      rw[hq,Pi.zero_apply]
      simp[tailPower,not_lt.mpr hc.le]
    rw[physicalTailMoment_scaled_measure _ (hκ i),hZ,mul_zero]
    norm_num
  | insert j S hj ih=>
    have hJ:=hx j (Finset.mem_insert_self _ _)
    have hS:=ih (fun k hk=>hx k (Finset.mem_insert_of_mem hk))
    simpa only[Finset.sum_insert hj] using uniformPhysicalTail_add M hM κ hκ (x j) (fun i=>∑k∈S,x k i) hJ hS

theorem surfaceL2_finset_sum {M:Set (E (n+2))} (hM:Hypersurface M)
    {ι:Type*}(S:Finset ι)(a:ι→SmoothPhysicalTrace n)
    (hs:Continuous (fun x=>∑j∈S,(a j).value x)):
    surfaceL2 hM (fun x=>∑j∈S,(a j).value x) hs=∑j∈S,(a j).vec hM:=by
  classical
  induction S using Finset.induction_on with
  | empty=>
    apply Lp.ext
    filter_upwards[surfaceL2_ae hM (fun x=>∑j∈(∅:Finset ι),(a j).value x) hs,
      Lp.coeFn_zero ℝ 2 (surfaceMeasure M)] with x hx h0
    exact hx.trans (by simpa only[Finset.sum_empty,Pi.zero_apply] using h0.symm)
  | insert j S hj ih=>
    have he: (fun x=>∑k∈insert j S,(a k).value x)=
        fun x=>(a j).value x+∑k∈S,(a k).value x:=by funext x;simp[Finset.sum_insert hj]
    have hSmooth:ContDiff ℝ ∞ (fun x=>∑k∈S,(a k).value x):=by
      apply ContDiff.sum
      exact fun k hk=>(a k).smooth
    have hcont:=hSmooth.continuous
    calc
      _=surfaceL2 hM (fun x=>(a j).value x+∑k∈S,(a k).value x) ((a j).smooth.continuous.add hcont):=
        surfaceL2_congr hM hs _ (Eventually.of_forall (fun x=>congrFun he x))
      _=(a j).vec hM+surfaceL2 hM (fun x=>∑k∈S,(a k).value x) hcont:=surfaceL2_add hM (a j).smooth.continuous hcont
      _=_:=by rw[ih hcont,Finset.sum_insert hj]

theorem positivePowerSum_vec {M:Set (E (n+2))}(hM:Hypersurface M)(hn:0<n){t:ℝ}(ht:0<t)
    (K:SmoothPhysicalTrace n)(l u:ℕ):
    (positivePowerSum hM hn ht K l u).vec hM=∑j∈Finset.Icc l u,(fullP hM t)^[j] (K.vec hM):=by
  let A:=positivePowerSum hM hn ht K l u
  change surfaceL2 hM (fun x=>∑j∈Finset.Icc l u,(positivePowerTrace hM hn ht K j).value x)
    A.smooth.continuous=_
  apply (surfaceL2_finset_sum hM (Finset.Icc l u) (positivePowerTrace hM hn ht K) _).trans
  exact Finset.sum_congr rfl fun j hj=>SmoothPhysicalTrace.vec_resolvent_iterate hM hn ht j K

/-- The true full sum H inherits every fixed positive tail, without
assuming a uniform total L² or L³/² mass. -/
theorem positivePowerSum_uniform_tail (M:ℕ→Set (E (n+2)))(hM:∀i,Hypersurface (M i))
    (hn:0<n)(t κ:ℕ→ℝ)(ht:∀i,0<t i)(hκ:∀i,0≤κ i)
    (K:ℕ→SmoothPhysicalTrace n)(hK:UniformPhysicalTail M κ (fun i=>(K i).vec (hM i)))
    (l u:ℕ):
    UniformPhysicalTail M κ (fun i=>(positivePowerSum (hM i) hn (ht i) (K i) l u).vec (hM i)):=by
  have he:(fun i=>(positivePowerSum (hM i) hn (ht i) (K i) l u).vec (hM i))=
     fun i=>∑j∈Finset.Icc l u,(fullP (hM i) (t i))^[j] ((K i).vec (hM i)):=by
    funext i
    exact positivePowerSum_vec (hM i) hn (ht i) (K i) l u
  rw[he]
  exact uniformPhysicalTail_sum (Finset.Icc l u) M hM κ hκ
    (fun j i=>(fullP (hM i) (t i))^[j] ((K i).vec (hM i)))
    (fun j _=>uniformPhysicalTail_P_iterate M hM t κ ht hκ _ hK j)

end YauGap.Limit
