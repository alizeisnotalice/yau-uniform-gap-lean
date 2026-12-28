module
public import YauGap.Limit.ActualMajorantResolved
public import YauGap.Limit.SelectedCenterInput

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Normalization Hodge Intrinsic YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}

/-- One actual common-trace H extension and its literal physical
preceding-power source, on the identical selected normal sequence. -/
structure ActualSelectedPositiveH (P:SelectedPhysicalData M hM)(hn:0<n)(i:ℕ) where
  h : SmoothPhysicalTrace n
  charge : SmoothPhysicalTrace n
  A : ActualChamberExtension ((P.filtered hn).hM i) ((P.filtered hn).hc i) h.value h.smooth
  trace_eq : EqOn h.value (selectedPositiveH P hn i).value ((P.filtered hn).M i)
  value_sum : ∀q∈unitSphere n,A.value q=∑j∈Finset.Icc (n+6) (2*(n+8)),
    (positivePowerChamber ((P.filtered hn).hM i) ((P.filtered hn).hc i) hn
      (div_pos (P.hσ i) (P.hκ i)) (P.H i) j).value q
  gradient_sum : ∀s q,q∈region ((P.filtered hn).M i) ((P.filtered hn).c i) s→
    roundGradient (A.chambers s) q=∑j∈Finset.Icc (n+6) (2*(n+8)),
    roundGradient ((positivePowerChamber ((P.filtered hn).hM i) ((P.filtered hn).hc i) hn
      (div_pos (P.hσ i) (P.hκ i)) (P.H i) j).chambers s) q
  charge_eq : ∀q∈((P.filtered hn).M i),charge.value q=
    (∑j∈Finset.Icc (n+6) (2*(n+8)),(positivePowerTrace ((P.filtered hn).hM i) hn
      (div_pos (P.hσ i) (P.hκ i)) (P.H i) (j-1)).value q)-h.value q
  pair : IsNormalPair ((P.filtered hn).hM i) (h.vec ((P.filtered hn).hM i))
    ((P.κ i/P.σ i) • charge.vec ((P.filtered hn).hM i))
  hess : P.σ i*(∫q,glueSphereRegions ((P.filtered hn).M i) ((P.filtered hn).c i)
    (sphereHessianSquared∘radialExtension∘A.chambers) q∂sphereVolume n)≤
    2*((Finset.Icc (n+6) (2*(n+8))).card:ℝ)^2*
      centeredIntrinsicDefect ((P.filtered hn).M i) ((P.filtered hn).area i) ((n:ℝ)/2) (P.H i).value

theorem exists_actualSelectedPositiveH (P:SelectedPhysicalData M hM)(hn:0<n)(i:ℕ):
    Nonempty (ActualSelectedPositiveH P hn i):=by
  let Q:=P.filtered hn
  let ht:=div_pos (P.hσ i) (P.hκ i)
  let S:=Finset.Icc (n+6) (2*(n+8))
  let W:=traceSum S (fun j=>positivePowerTrace (Q.hM i) hn ht (P.H i) (j-1))
  let Z:=W.resolvent (Q.hM i) hn ht
  let R:=W.difference Z
  obtain ⟨A,hEq,hVal,hGrad,hHess⟩:=exists_positivePowerSum_resolved (Q.hM i) (Q.hc i)
    hn (P.hκ i) (P.hσ i) (P.H i) (l:=n+6) (u:=2*(n+8)) (by omega)
  have he:Z.vec (Q.hM i)=fullP (Q.hM i) (P.σ i/P.κ i) (W.vec (Q.hM i)):=
    SmoothPhysicalTrace.vec_resolvent (Q.hM i) hn ht W
  have hr:R.vec (Q.hM i)=fullR (Q.hM i) (P.σ i/P.κ i) (W.vec (Q.hM i)):=by
    rw[SmoothPhysicalTrace.vec_difference,he]
    exact sub_eq_of_eq_add ((full_split (Q.hM i) _ _).symm.trans (add_comm _ _))
  have hPair:=Frequency.adjacent_smooth_normal_pair (Q.hM i) (P.hκ i) (P.hσ i)
    (W.vec (Q.hM i)) Z.smooth R.smooth he hr
  exact ⟨⟨Z,R,A,(A.eqOn_value.symm.trans hEq),hVal,hGrad,(fun q hq=>rfl),hPair,hHess⟩⟩

namespace ActualSelectedPositiveH

variable {P:SelectedPhysicalData M hM}{hn:0<n}{i:ℕ}(D:ActualSelectedPositiveH P hn i)

theorem nonnegative:∀x∈unitSphere n,0≤D.A.value x:=by
  intro x hx
  rw[D.value_sum x hx]
  exact Finset.sum_nonneg fun j hj=>positivePowerChamber_nonneg ((P.filtered hn).hM i)
    ((P.filtered hn).hc i) hn (div_pos (P.hσ i) (P.hκ i)) (P.H i)
    (fun q hq=>(abs_nonneg _).trans (P.majorant i q)) j x hx

theorem actual_distribution (U:Set (E (n+2))):
    localPositiveSourceDistribution (ENNReal.ofReal (P.σ i)⁻¹ • (P.filtered hn).area i)
      U D.A.value D.charge.value:=by
  intro φ hφ hSup
  have hEq:=actual_normalPair_distribution_centered ((P.filtered hn).hM i) ((P.filtered hn).hc i)
    D.h.smooth D.charge.smooth D.A (P.hκ i).le (P.hσ i) D.pair hφ
  rw[hEq]
  have he:(∫y,D.charge.value y*φ y∂(ENNReal.ofReal (P.σ i)⁻¹ • (P.filtered hn).area i))=
      (P.σ i)⁻¹*(∫y,D.charge.value y*φ y∂(P.filtered hn).area i):=by
    rw[integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr (P.hσ i).le),smul_eq_mul]
  rw[he]
  rfl

theorem charge_abs_le_previous_plus_H {x:E (n+2)}(hx:x∈(P.filtered hn).M i):
    |D.charge.value x|≤(∑j∈Finset.Icc (n+6) (2*(n+8)),
      (positivePowerChamber ((P.filtered hn).hM i) ((P.filtered hn).hc i) hn
        (div_pos (P.hσ i) (P.hκ i)) (P.H i) (j-1)).value x)+D.A.value x:=by
  rw[D.charge_eq x hx,←D.A.eqOn_value hx]
  have he:(∑j∈Finset.Icc (n+6) (2*(n+8)),(positivePowerTrace ((P.filtered hn).hM i) hn
      (div_pos (P.hσ i) (P.hκ i)) (P.H i) (j-1)).value x)=
    ∑j∈Finset.Icc (n+6) (2*(n+8)),(positivePowerChamber ((P.filtered hn).hM i) ((P.filtered hn).hc i) hn
       (div_pos (P.hσ i) (P.hκ i)) (P.H i) (j-1)).value x:=by
    exact Finset.sum_congr rfl fun j _=>((positivePowerChamber ((P.filtered hn).hM i)
      ((P.filtered hn).hc i) hn (div_pos (P.hσ i) (P.hκ i)) (P.H i) (j-1)).eqOn_value hx).symm
  rw[he]
  have hA:=D.nonnegative x (((P.filtered hn).hM i).2.2.1 x hx)
  have hSum:0≤∑j∈Finset.Icc (n+6) (2*(n+8)),(positivePowerChamber ((P.filtered hn).hM i)
      ((P.filtered hn).hc i) hn (div_pos (P.hσ i) (P.hκ i)) (P.H i) (j-1)).value x:=
    Finset.sum_nonneg fun j _=>positivePowerChamber_nonneg ((P.filtered hn).hM i)
      ((P.filtered hn).hc i) hn (div_pos (P.hσ i) (P.hκ i)) (P.H i)
      (fun q hq=>(abs_nonneg _).trans (P.majorant i q)) (j-1) x (((P.filtered hn).hM i).2.2.1 x hx)
  exact (abs_sub _ _).trans_eq (by rw[abs_of_nonneg hSum,abs_of_nonneg hA])

end ActualSelectedPositiveH
end YauGap.Limit
