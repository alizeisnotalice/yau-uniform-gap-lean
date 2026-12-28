module
public import YauGap.Limit.FilteredPowerGradient
public import YauGap.Limit.ActualMajorantResolved

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:Set (E (n+2))}{c:Round n→Bool}

/-- The precise local ingredient consumed from the positive-resolvent
estimate: value and scaled one-sided gradient on the actual physical ball.
The actual canonical P^j potential is retained, not just a surface value. -/
def positivePowerLocalBound (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    (hn:0<n){t:ℝ}(ht:0<t)(K:SmoothPhysicalTrace n)(j:ℕ)
    (x:E (n+2))(d r C:ℝ):Prop:=
  let A:=positivePowerChamber hM hc hn ht K j
  (∀y∈ball x r∩unitSphere n,A.value y≤C*A.value x)∧
  (∀s y,y∈region M c s→y∈ball x r→d*‖roundGradient (A.chambers s) y‖≤C*A.value x)

/-- Once the true §4.2 gradient/value bound is known for each member
of a fixed positive family, its actual sum H has the same local
bound with the very same coefficient. -/
theorem positivePowerSum_local_bound (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    (hn:0<n){t:ℝ}(ht:0<t)(K:SmoothPhysicalTrace n)
    {l u:ℕ}(x:E (n+2)){d r C:ℝ}(hd:0<d)
    (hLocal:∀j∈Finset.Icc l u,positivePowerLocalBound hM hc hn ht K j x d r C)
    (A:ActualChamberExtension hM hc (positivePowerSum hM hn ht K l u).value
      (positivePowerSum hM hn ht K l u).smooth)(hx:x∈unitSphere n):
    (∀y∈ball x r∩unitSphere n,A.value y≤C*A.value x)∧
    (∀s y,y∈region M c s→y∈ball x r→d*‖roundGradient (A.chambers s) y‖≤C*A.value x):=by
  let S:=Finset.Icc l u
  let a:=positivePowerTrace hM hn ht K
  let B:=positivePowerChamber hM hc hn ht K
  let A':ActualChamberExtension hM hc (traceSum S a).value (traceSum S a).smooth:=A
  have hSum:=ActualChamberExtension.traceSum_value_gradient S a B A'
  have hX:A.value x=∑j∈S,(B j).value x:=hSum.1 x hx
  refine ⟨?_ ,?_⟩
  · intro y hy
    have he:A.value y=∑j∈S,(B j).value y:=hSum.1 y hy.2
    rw[he,hX,Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj=>(hLocal j hj).1 y hy
  · intro s y hy hyr
    have he:roundGradient (A.chambers s) y=∑j∈S,roundGradient ((B j).chambers s) y:=hSum.2 s y hy
    rw[he,hX,Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hd.le).trans ?_
    rw[Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj=>(hLocal j hj).2 s y hy hyr

/-- Actual local gradient of any signed filter: the positive inputs
(K±h)/2 are both below K and their canonical P-powers are compared
pointwise before expanding the residual polynomial. This is the
literal binomial argument used for w,V in §4.5. -/
theorem physicalFilter_local_grad_bound (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    (hn:0<n){t:ℝ}(ht:0<t)(h K:SmoothPhysicalTrace n)(hK:∀q∈M,|h.value q|≤K.value q)
    {l u p a b:ℕ}(ha:l≤a)(hu:a+b≤u)(x:E (n+2)){d r C:ℝ}(hd:0<d)(hC:0≤C)
    (hLocal:∀(s:Bool) j,j∈Finset.Icc l u→
      positivePowerLocalBound hM hc hn ht (smoothMajorantPart h K s) j x d r C)
    (A:ActualChamberExtension hM hc (physicalFilter hM hn ht p a b h).value
      (physicalFilter hM hn ht p a b h).smooth)
    (H:ActualChamberExtension hM hc (positivePowerSum hM hn ht K l u).value
      (positivePowerSum hM hn ht K l u).smooth)(hx:x∈unitSphere n):
    ∀s y,y∈region M c s→y∈ball x r→
      d*‖roundGradient (A.chambers s) y‖≤(4:ℝ)^p*(2:ℝ)^b*(2*C*H.value x):=by
  let S:=Finset.Icc l u
  let A':ActualChamberExtension hM hc (traceSum S (positivePowerTrace hM hn ht K)).value
      (traceSum S (positivePowerTrace hM hn ht K)).smooth:=H
  have hSum:=ActualChamberExtension.traceSum_value_gradient S (positivePowerTrace hM hn ht K)
    (positivePowerChamber hM hc hn ht K) A'
  have hX:H.value x=∑j∈S,(positivePowerChamber hM hc hn ht K j).value x:=hSum.1 x hx
  have hH(j:ℕ)(hj:j∈S):(positivePowerChamber hM hc hn ht K j).value x≤H.value x:=by
    rw[hX]
    exact Finset.single_le_sum (fun k hk=>positivePowerChamber_nonneg hM hc hn ht K
      (fun q hq=>(abs_nonneg _).trans (hK q hq)) k x hx) hj
  intro s y hy hyr
  have hGrad(j:ℕ)(hj:j∈S):‖roundGradient ((positivePowerChamber hM hc hn ht h j).chambers s) y‖≤
      (2*C*H.value x)/d:=by
    apply (le_div_iff₀ hd).2
    rw[signedPower_gradient_decomposition hM hc hn ht h K j s hy]
    have hNorm:=norm_sub_le
      (roundGradient ((positivePowerChamber hM hc hn ht (smoothMajorantPart h K true) j).chambers s) y)
      (roundGradient ((positivePowerChamber hM hc hn ht (smoothMajorantPart h K false) j).chambers s) y)
    have h1:=((hLocal true j hj).2 s y hy hyr).trans
      (mul_le_mul_of_nonneg_left ((smoothMajorantPart_power_domination hM hc hn ht h K hK true j x hx).trans (hH j hj)) hC)
    have h2:=((hLocal false j hj).2 s y hy hyr).trans
      (mul_le_mul_of_nonneg_left ((smoothMajorantPart_power_domination hM hc hn ht h K hK false j x hx).trans (hH j hj)) hC)
    have h3:=mul_le_mul_of_nonneg_right hNorm hd.le
    rw[mul_comm _ d,add_mul,mul_comm _ d,mul_comm _ d] at h3
    nlinarith[h1,h2]
  have hR:=physicalFilter_gradient_bound hM hc hn ht h ha hu s hy hGrad A
  calc
    _≤d*((4:ℝ)^p*(2:ℝ)^b*((2*C*H.value x)/d)):=mul_le_mul_of_nonneg_left hR hd.le
    _=_:=by field_simp[hd.ne'] <;> ring

end YauGap.Limit
