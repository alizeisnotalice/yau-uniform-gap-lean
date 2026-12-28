module
public import YauGap.Limit.SelectedHPhysical
public import YauGap.Limit.ActualLocalFilterBounds

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Normalization Hodge Intrinsic YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}

def selectedResolvedH (P:SelectedPhysicalData M hM)(hn:0<n)(i:ℕ):ActualSelectedPositiveH P hn i:=
  Classical.choice (exists_actualSelectedPositiveH P hn i)

theorem selectedResolvedH_uniform_hessian (P:SelectedPhysicalData M hM)(hn:0<n):
    ∃W≥0,∀i,P.σ i*(∫q,glueSphereRegions ((P.filtered hn).M i) ((P.filtered hn).c i)
      (sphereHessianSquared∘radialExtension∘(selectedResolvedH P hn i).A.chambers) q
      ∂sphereVolume n)≤W:=by
  obtain ⟨C,hC,hDef⟩:=P.majorant_bounded
  let S:=Finset.Icc (n+6) (2*(n+8))
  refine ⟨2*(S.card:ℝ)^2*C,by positivity,fun i=>?_⟩
  exact (selectedResolvedH P hn i).hess.trans
    (mul_le_mul_of_nonneg_left (hDef i).1 (by positivity))

/-- Literal compensated source bound for H: the same local mass
parameter multiplies all preceding-power charges, so summing does not
introduce an uncontrolled inverse local mass. The required common
parameter estimates are exactly the actual §4.2 preceding-power bounds. -/
theorem ActualSelectedPositiveH.local_compensated_charge
    {P:SelectedPhysicalData M hM}{hn:0<n}{i:ℕ}(D:ActualSelectedPositiveH P hn i)
    {x y:E (n+2)}(hx:x∈unitSphere n)(hy:y∈(P.filtered hn).M i)
    {δ A C:ℝ}(hδ:0≤δ)(hδC:δ≤C)(hA:0≤A)
    (hPrev:∀j∈Finset.Icc (n+6) (2*(n+8)),δ*
      (positivePowerChamber ((P.filtered hn).hM i) ((P.filtered hn).hc i) hn
        (div_pos (P.hσ i) (P.hκ i)) (P.H i) (j-1)).value y≤
      A*(positivePowerChamber ((P.filtered hn).hM i) ((P.filtered hn).hc i) hn
        (div_pos (P.hσ i) (P.hκ i)) (P.H i) j).value x)
    (hValue:∀j∈Finset.Icc (n+6) (2*(n+8)),
      (positivePowerChamber ((P.filtered hn).hM i) ((P.filtered hn).hc i) hn
        (div_pos (P.hσ i) (P.hκ i)) (P.H i) j).value y≤
      A*(positivePowerChamber ((P.filtered hn).hM i) ((P.filtered hn).hc i) hn
        (div_pos (P.hσ i) (P.hκ i)) (P.H i) j).value x):
    δ*|D.charge.value y|≤A*(1+C)*D.A.value x:=by
  let S:=Finset.Icc (n+6) (2*(n+8))
  let Z:=positivePowerChamber ((P.filtered hn).hM i) ((P.filtered hn).hc i) hn
    (div_pos (P.hσ i) (P.hκ i)) (P.H i)
  have hs:δ*(∑j∈S,(Z (j-1)).value y)≤A*D.A.value x:=by
    rw[D.value_sum x hx,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj=>hPrev j hj
  have hV:D.A.value y≤A*D.A.value x:=by
    rw[D.value_sum y (((P.filtered hn).hM i).2.2.1 y hy),D.value_sum x hx,Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj=>hValue j hj
  calc
    _≤δ*((∑j∈S,(Z (j-1)).value y)+D.A.value y):=mul_le_mul_of_nonneg_left
      (D.charge_abs_le_previous_plus_H hy) hδ
    _≤A*D.A.value x+C*(A*D.A.value x):=by
      rw[mul_add]
      exact add_le_add hs ((mul_le_mul_of_nonneg_left hV hδ).trans
        (mul_le_mul_of_nonneg_right hδC (mul_nonneg hA (D.nonnegative x hx))))
    _=_:=by ring

/-- True finite H value/gradient local algebra on the actual resolved H
record, with no separate representative at the interface. -/
theorem ActualSelectedPositiveH.local_bounds
    {P:SelectedPhysicalData M hM}{hn:0<n}{i:ℕ}(D:ActualSelectedPositiveH P hn i)
    {x:E (n+2)}(hx:x∈unitSphere n){d r C:ℝ}(hd:0<d)
    (hLocal:∀j∈Finset.Icc (n+6) (2*(n+8)),positivePowerLocalBound
      ((P.filtered hn).hM i) ((P.filtered hn).hc i) hn (div_pos (P.hσ i) (P.hκ i))
      (P.H i) j x d r C):
    (∀y∈ball x r∩unitSphere n,D.A.value y≤C*D.A.value x)∧
    (∀s y,y∈region ((P.filtered hn).M i) ((P.filtered hn).c i) s→
      y∈ball x r→d*‖roundGradient (D.A.chambers s) y‖≤C*D.A.value x):=by
  refine ⟨?_ ,?_⟩
  · intro y hy
    rw[D.value_sum y hy.2,D.value_sum x hx,Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj=>(hLocal j hj).1 y hy
  · intro s y hy hyr
    rw[D.gradient_sum s y hy,D.value_sum x hx,Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hd.le).trans ?_
    rw[Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj=>(hLocal j hj).2 s y hy hyr

end YauGap.Limit
