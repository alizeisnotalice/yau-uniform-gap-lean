module
public import YauGap.Limit.ActualMajorantChambers

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Normalization Hodge Intrinsic
  YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:Set (E (n+2))}{c:Round n→Bool}

/-- The actual finite positive power sum is a single resolvent of the
sum of its literal preceding powers (same indices and same normalized
input). This gives its true charge, not an abstract bounded source. -/
theorem positivePowerSum_resolvent_vec (hM:Hypersurface M)(hn:0<n){t:ℝ}(ht:0<t)
    (K:SmoothPhysicalTrace n){l u:ℕ}(hl:1≤l):
    let S:=Finset.Icc l u
    let W:=traceSum S (fun j=>positivePowerTrace hM hn ht K (j-1))
    let H:=positivePowerSum hM hn ht K l u
    H.vec hM=fullP hM t (W.vec hM):=by
  intro S W H
  rw[show W.vec hM=∑j∈S,(positivePowerTrace hM hn ht K (j-1)).vec hM from traceSum_vec _ _ _,
    show H.vec hM=∑j∈S,(fullP hM t)^[j] (K.vec hM) from positivePowerSum_vec hM hn ht K l u,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj1:1≤j:=hl.trans (Finset.mem_Icc.mp hj).1
  rw[show (positivePowerTrace hM hn ht K (j-1)).vec hM=
      (fullP hM t)^[j-1] (K.vec hM) from SmoothPhysicalTrace.vec_resolvent_iterate hM hn ht _ K]
  exact ((iterate_succ_apply' (fullP hM t) (j-1) (K.vec hM)).symm.trans
    (by rw[show (j-1).succ=j by omega])).symm

theorem positivePowerSum_predecessor_defect (hM:Hypersurface M)(hn:0<n){t κ:ℝ}(ht:0<t)(hκ:0<κ)
    (K:SmoothPhysicalTrace n)(l u:ℕ):
    let S:=Finset.Icc l u
    let W:=traceSum S (fun j=>positivePowerTrace hM hn ht K (j-1))
    centeredIntrinsicDefect M (ENNReal.ofReal κ•surfaceMeasure M) ((n:ℝ)/2) W.value≤
      (S.card:ℝ)^2*centeredIntrinsicDefect M (ENNReal.ofReal κ•surfaceMeasure M) ((n:ℝ)/2) K.value:=by
  intro S W
  rw[←centeredPhysicalTest_scaled_defect hM hκ,←centeredPhysicalTest_scaled_defect hM hκ]
  have h:=centeredPhysicalTest_sum_defect hM hn S (fun j:ℕ=>positivePowerTrace hM hn ht K (j-1))
    (fun j _=>centeredPhysicalTest_resolvent_iterate_contract hM hn ht (j-1) K)
  exact (mul_le_mul_of_nonneg_left h hκ.le).trans_eq (by ring)

/-- Actual H can be taken as this canonical resolvent chamber with
the true finite-sum boundary trace. Its regular Hessian is controlled
by the original majorant's centered defect alone, and its value and
gradient are exactly the sum of the prescribed positive-power values
and one-sided gradients on the same domain. -/
theorem exists_positivePowerSum_resolved (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    (hn:0<n){κ σ:ℝ}(hκ:0<κ)(hσ:0<σ)(K:SmoothPhysicalTrace n){l u:ℕ}(hl:1≤l):
    let ht:=div_pos hσ hκ
    let S:=Finset.Icc l u
    let W:=traceSum S (fun j=>positivePowerTrace hM hn ht K (j-1))
    let H:=positivePowerSum hM hn ht K l u
    let Z:=W.resolvent hM hn ht
    ∃ A:ActualChamberExtension hM hc Z.value Z.smooth,
      EqOn A.value H.value M∧
      (∀q∈unitSphere n,A.value q=∑j∈S,(positivePowerChamber hM hc hn ht K j).value q)∧
      (∀s q,q∈region M c s → roundGradient (A.chambers s) q=
        ∑j∈S,roundGradient ((positivePowerChamber hM hc hn ht K j).chambers s) q)∧
      σ*(∫q,glueSphereRegions M c (sphereHessianSquared∘radialExtension∘A.chambers) q
        ∂sphereVolume n)≤2*(S.card:ℝ)^2*
          centeredIntrinsicDefect M (ENNReal.ofReal κ•surfaceMeasure M) ((n:ℝ)/2) K.value:=by
  intro ht S W H Z
  obtain ⟨A⟩:=exists_actualChamberExtension hM hc Z.smooth
  obtain ⟨B⟩:=exists_actualChamberExtension hM hc H.smooth
  have he:H.vec hM=Z.vec hM:=(positivePowerSum_resolvent_vec hM hn ht K hl).trans
    (SmoothPhysicalTrace.vec_resolvent hM hn ht W).symm
  have hTr:EqOn Z.value H.value M:=eqOn_of_surfaceL2_eq hM Z.smooth.continuous H.smooth.continuous he.symm
  let hB:ActualChamberExtension hM hc
      (traceSum S (positivePowerTrace hM hn ht K)).value
      (traceSum S (positivePowerTrace hM hn ht K)).smooth:=B
  have hSum:=ActualChamberExtension.traceSum_value_gradient S (positivePowerTrace hM hn ht K)
    (positivePowerChamber hM hc hn ht K) hB
  refine ⟨A,A.eqOn_value.trans hTr,?_ ,?_ ,?_⟩
  · intro q hq
    exact (A.value_eq_of_trace B hTr hq).trans (show B.value q=_ from hSum.1 q hq)
  · intro s q hq
    exact (A.grad_eq_of_trace B hTr s hq).trans (show roundGradient (B.chambers s) q=_ from hSum.2 s q hq)
  · exact (actual_resolvent_centered_hessian hM hn hc hκ hσ W A).trans
      ((mul_le_mul_of_nonneg_left (positivePowerSum_predecessor_defect hM hn ht hκ K l u) (by norm_num:0≤(2:ℝ))).trans_eq (by ring))

end YauGap.Limit
