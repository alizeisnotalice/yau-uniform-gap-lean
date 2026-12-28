module
public import YauGap.Limit.ActualMajorantEnergy

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Normalization Hodge Intrinsic
  YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:Set (E (n+2))}

def traceSum {ι:Type*}(S:Finset ι)(a:ι→SmoothPhysicalTrace n):SmoothPhysicalTrace n where
  value x:=∑j∈S,(a j).value x
  smooth:=by apply ContDiff.sum;exact fun j hj=>(a j).smooth

theorem traceSum_vec (hM:Hypersurface M){ι:Type*}(S:Finset ι)(a:ι→SmoothPhysicalTrace n):
    (traceSum S a).vec hM=∑j∈S,(a j).vec hM:=
  surfaceL2_finset_sum hM S a _

theorem centeredPhysicalTest_sum (hM:Hypersurface M){ι:Type*}(S:Finset ι)(a:ι→SmoothPhysicalTrace n):
    centeredPhysicalTest hM (traceSum S a)=∑j∈S,centeredPhysicalTest hM (a j):=by
  apply embed_injective hM
  rw[embed_centeredPhysicalTest,traceSum_vec,map_sum,map_sum]
  exact Finset.sum_congr rfl fun j hj=>(embed_centeredPhysicalTest hM (a j)).symm

/-- True quadratic defect of a finite sum bounded by squared cardinality
times a shared bound for its terms. The cross bound is proved by
positivity of the actual centered quadratic form. -/
theorem centeredPhysicalTest_sum_defect (hM:Hypersurface M)(hn:0<n)
    {ι:Type*}(S:Finset ι)(a:ι→SmoothPhysicalTrace n){D:ℝ}
    (hD:∀j∈S,B hM (centeredPhysicalTest hM (a j)) (centeredPhysicalTest hM (a j))≤D):
    B hM (centeredPhysicalTest hM (traceSum S a)) (centeredPhysicalTest hM (traceSum S a))≤
      (S.card:ℝ)^2*D:=by
  let x:=fun j=>centeredPhysicalTest hM (a j)
  have hCross (j:ι)(hj:j∈S)(k:ι)(hk:k∈S):B hM (x j) (x k)≤D:=by
    have he:=B_cross_abs_le_sum hM hn (x j) (x k)
    exact (le_abs_self _).trans (he.trans (by dsimp[x] at *;linarith[hD j hj,hD k hk]))
  rw[centeredPhysicalTest_sum]
  change B hM (∑j∈S,x j) (∑j∈S,x j)≤_
  rw[map_sum]
  simp only[map_sum]
  have hEval (j:ι):(∑k∈S,B hM (x k)) (x j)=∑k∈S,B hM (x k) (x j):=
    map_sum (ContinuousLinearMap.apply ℝ ℝ (x j)) _ _
  simp only[hEval]
  calc
    _≤∑j∈S,∑k∈S,D:=Finset.sum_le_sum fun j hj=>Finset.sum_le_sum fun k hk=>hCross k hk j hj
    _=_:=by simp;ring

theorem positivePowerSum_defect (hM:Hypersurface M)(hn:0<n){t κ:ℝ}(ht:0<t)(hκ:0<κ)
    (K:SmoothPhysicalTrace n)(l u:ℕ):
    centeredIntrinsicDefect M (ENNReal.ofReal κ•surfaceMeasure M) ((n:ℝ)/2)
      (positivePowerSum hM hn ht K l u).value≤
      ((Finset.Icc l u).card:ℝ)^2*
        centeredIntrinsicDefect M (ENNReal.ofReal κ•surfaceMeasure M) ((n:ℝ)/2) K.value:=by
  have he:positivePowerSum hM hn ht K l u=traceSum (Finset.Icc l u) (positivePowerTrace hM hn ht K):=rfl
  rw[he,←centeredPhysicalTest_scaled_defect hM hκ,←centeredPhysicalTest_scaled_defect hM hκ]
  have h:=centeredPhysicalTest_sum_defect hM hn (Finset.Icc l u) (positivePowerTrace hM hn ht K)
    (fun j _=>centeredPhysicalTest_resolvent_iterate_contract hM hn ht j K)
  exact (mul_le_mul_of_nonneg_left h hκ.le).trans_eq (by ring)

/-- Actual full resolvent preserves the unnormalized trace integral.
This controls the constant part of the positive majorant, even if
the total normalized area diverges. -/
theorem actual_resolvent_surface_mean (hM:Hypersurface M)(hn:0<n){t:ℝ}(ht:0<t)
    (K:SmoothPhysicalTrace n):
    (∫q,(K.resolvent hM hn ht).value q∂surfaceMeasure M)=∫q,K.value q∂surfaceMeasure M:=by
  rw[←inner_surfaceL2_one hM (K.resolvent hM hn ht).smooth.continuous,
    ←inner_surfaceL2_one hM K.smooth.continuous]
  change ⟪(K.resolvent hM hn ht).vec hM,surfaceOneL2 hM⟫_ℝ=⟪K.vec hM,surfaceOneL2 hM⟫_ℝ
  rw[SmoothPhysicalTrace.vec_resolvent]
  have he:=congrArg (fun p:ScalarL2 M=>⟪p,surfaceOneL2 hM⟫_ℝ) (full_split hM t (K.vec hM))
  change ⟪fullP hM t (K.vec hM)+fullR hM t (K.vec hM),surfaceOneL2 hM⟫_ℝ=_ at he
  rw[inner_add_left,(centered_iff hM _).mp (fullR_centered_mem hM t (K.vec hM)),add_zero] at he
  exact he

theorem positivePowerTrace_mean (hM:Hypersurface M)(hn:0<n){t:ℝ}(ht:0<t)
    (K:SmoothPhysicalTrace n)(j:ℕ):
    (∫q,(positivePowerTrace hM hn ht K j).value q∂surfaceMeasure M)=∫q,K.value q∂surfaceMeasure M:=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    change (∫q,((SmoothPhysicalTrace.resolvent hM hn ht)^[j+1] K).value q∂surfaceMeasure M)=_
    rw[iterate_succ_apply']
    exact (actual_resolvent_surface_mean hM hn ht _).trans ih

theorem positivePowerSum_meanMass (hM:Hypersurface M)(hn:0<n){t κ:ℝ}(ht:0<t)(hκ:0≤κ)
    (K:SmoothPhysicalTrace n)(l u:ℕ):
    meanConstantMass (ENNReal.ofReal κ•surfaceMeasure M) (positivePowerSum hM hn ht K l u).value=
      ((Finset.Icc l u).card:ℝ)^2*meanConstantMass (ENNReal.ofReal κ•surfaceMeasure M) K.value:=by
  let S:=Finset.Icc l u
  let H:=positivePowerSum hM hn ht K l u
  have hMean:(∫q,H.value q∂surfaceMeasure M)=(S.card:ℝ)*∫q,K.value q∂surfaceMeasure M:=by
    change (∫q,∑j∈S,(positivePowerTrace hM hn ht K j).value q∂surfaceMeasure M)=_
    rw[integral_finsetSum]
    · simp only[positivePowerTrace_mean hM hn ht K,Finset.sum_const,nsmul_eq_mul]
    · intro j hj
      exact surface_integrable_of_continuousOn hM (positivePowerTrace hM hn ht K j).smooth.continuous.continuousOn
  unfold meanConstantMass
  rw[integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal hκ,smul_eq_mul,smul_eq_mul]
  change (κ*(∫q,H.value q∂surfaceMeasure M))^2/(ENNReal.ofReal κ•surfaceMeasure M).real univ=
    (S.card:ℝ)^2*((κ*(∫q,K.value q∂surfaceMeasure M))^2/(ENNReal.ofReal κ•surfaceMeasure M).real univ)
  rw[hMean]
  ring

end YauGap.Limit
