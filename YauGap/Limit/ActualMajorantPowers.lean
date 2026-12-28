module
public import YauGap.Frequency.PhysicalTailTransfer
public import YauGap.Limit.ChamberComparison

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:Set (E (n+2))}

def positivePowerTrace (hM:Hypersurface M)(hn:0<n){t:ℝ}(ht:0<t)
    (K:SmoothPhysicalTrace n)(a:ℕ):SmoothPhysicalTrace n:=
  (SmoothPhysicalTrace.resolvent hM hn ht)^[a] K

def positivePowerSum (hM:Hypersurface M)(hn:0<n){t:ℝ}(ht:0<t)
    (K:SmoothPhysicalTrace n)(l u:ℕ):SmoothPhysicalTrace n where
  value x:=∑a∈Finset.Icc l u,(positivePowerTrace hM hn ht K a).value x
  smooth:=by
    apply ContDiff.sum
    intro a ha
    exact (positivePowerTrace hM hn ht K a).smooth

theorem continuous_surface_le_of_ae (hM:Hypersurface M){a b:E (n+2)→ℝ}
    (ha:Continuous a)(hb:Continuous b)
    (h:∀ᵐ x∂surfaceMeasure M,a x≤b x):∀x∈M,a x≤b x:=by
  intro x hx
  by_contra! hbad
  let O:={y:E (n+2)|b y<a y}
  have hO:IsOpen O:=isOpen_lt hb ha
  have hpos:=surfaceMeasure_pos_of_mem_open hM.2.2.2.1 hO hx hbad
  have hzero:surfaceMeasure M O=0:=measure_eq_zero_iff_ae_notMem.mpr
    (h.mono fun y hy=>(not_lt_of_ge hy))
  exact (ne_of_gt hpos) hzero

theorem fullP_iteration_abs_domination (hM:Hypersurface M){t:ℝ}(ht:0<t)
    {u v:ScalarL2 M}(h:∀ᵐ q∂surfaceMeasure M,|u q|≤v q)(a:ℕ):
    ∀ᵐ q∂surfaceMeasure M,|(fullP hM t)^[a] u q|≤(fullP hM t)^[a] v q:=by
  induction a with
  | zero=>exact h
  | succ a ih=>
    simp only[Function.iterate_succ_apply']
    let U:=(fullP hM t)^[a] u
    let V:=(fullP hM t)^[a] v
    have he1:∀ᵐ q∂surfaceMeasure M,U q≤V q:=ih.mono fun q hq=>(le_abs_self _).trans hq
    have he2:∀ᵐ q∂surfaceMeasure M,(-U:ScalarL2 M) q≤V q:=by
      filter_upwards[ih,Lp.coeFn_neg U] with q hq he
      rw[he,Pi.neg_apply]
      exact (neg_le_abs _).trans hq
    have h2:=fullP_mono hM ht he2
    rw[map_neg] at h2
    filter_upwards[fullP_mono hM ht he1,h2,Lp.coeFn_neg (fullP hM t U)] with q hq hq' hneg
    rw[hneg,Pi.neg_apply] at hq'
    exact abs_le.mpr ⟨by linarith,hq⟩

theorem positivePowerTrace_nonneg (hM:Hypersurface M)(hn:0<n){t:ℝ}(ht:0<t)
    (K:SmoothPhysicalTrace n)(hK:∀q∈M,0≤K.value q)(a:ℕ):
    ∀q∈M,0≤(positivePowerTrace hM hn ht K a).value q:=by
  have h0:∀ᵐ q∂surfaceMeasure M,0≤K.vec hM q:=by
    filter_upwards[surfaceL2_ae hM K.value K.smooth.continuous,
      ae_restrict_mem hM.1.measurableSet] with q hq hm
    exact hq ▸ hK q hm
  have he:∀ᵐ q∂surfaceMeasure M,0≤(fullP hM t)^[a] (K.vec hM) q:=by
    induction a with
    | zero=>exact h0
    | succ a ih=>rw[iterate_succ_apply'];exact fullP_nonneg hM ht ih
  rw[←SmoothPhysicalTrace.vec_resolvent_iterate hM hn ht a K] at he
  let A:=positivePowerTrace hM hn ht K a
  apply continuous_surface_le_of_ae hM continuous_const A.smooth.continuous
  change ∀ᵐ q∂surfaceMeasure M,0≤A.value q
  filter_upwards[he,surfaceL2_ae hM A.value A.smooth.continuous] with q hq hA
  exact hA ▸ hq

theorem positivePowerSum_nonneg (hM:Hypersurface M)(hn:0<n){t:ℝ}(ht:0<t)
    (K:SmoothPhysicalTrace n)(hK:∀q∈M,0≤K.value q)(l u:ℕ):
    ∀q∈M,0≤(positivePowerSum hM hn ht K l u).value q:=by
  intro q hq
  change 0≤∑a∈Finset.Icc l u,(positivePowerTrace hM hn ht K a).value q
  apply Finset.sum_nonneg
  exact fun a ha=>positivePowerTrace_nonneg hM hn ht K hK a q hq

/-- Each true P-power is dominated by the finite positive sum, and each
residual factor trades into at most two adjacent powers. No global
L² bound of the normalized selected sequence is used. -/
theorem power_residual_abs_domination (hM:Hypersurface M)(hn:0<n){t:ℝ}(ht:0<t)
    (h K:SmoothPhysicalTrace n)(hK:∀q∈M,|h.value q|≤K.value q)(l u:ℕ):
    ∀ b a:ℕ,l≤a→a+b≤u→
      ∀ᵐ q∂surfaceMeasure M,
      |(fullP hM t)^[a] ((fullR hM t)^[b] (h.vec hM)) q|≤
        (2:ℝ)^b*(positivePowerSum hM hn ht K l u).value q:=by
  have hAbs:∀ᵐ q∂surfaceMeasure M,|h.vec hM q|≤K.vec hM q:=by
    filter_upwards[surfaceL2_ae hM h.value h.smooth.continuous,
      surfaceL2_ae hM K.value K.smooth.continuous,ae_restrict_mem hM.1.measurableSet] with q hh hKq hq
    rw[show h.vec hM q=h.value q from hh,show K.vec hM q=K.value q from hKq]
    exact hK q hq
  have hNonneg:∀ q∈M,0≤K.value q:=fun q hq=>(abs_nonneg _).trans (hK q hq)
  intro b
  induction b with
  | zero=>
    intro a ha hu
    have H:=fullP_iteration_abs_domination hM ht hAbs a
    rw[←SmoothPhysicalTrace.vec_resolvent_iterate hM hn ht a K] at H
    let A:=positivePowerTrace hM hn ht K a
    filter_upwards[H,surfaceL2_ae hM A.value A.smooth.continuous,ae_restrict_mem hM.1.measurableSet] with q hq he hm
    change |(fullP hM t)^[a] (h.vec hM) q|≤(2:ℝ)^0*(positivePowerSum hM hn ht K l u).value q
    rw[pow_zero,one_mul]
    have hq' : |(fullP hM t)^[a] (h.vec hM) q|≤A.vec hM q:=hq
    rw[show A.vec hM q=A.value q from he] at hq'
    exact hq'.trans (Finset.single_le_sum (fun j hj=>positivePowerTrace_nonneg hM hn ht K hNonneg j q hm)
        (Finset.mem_Icc.mpr ⟨ha,by simpa using hu⟩))
  | succ b ih=>
    intro a ha hu
    let X:=(fullR hM t)^[b] (h.vec hM)
    have he:(fullP hM t)^[a] ((fullR hM t)^[b+1] (h.vec hM))=
        (fullP hM t)^[a] X-(fullP hM t)^[a+1] X:=by
      rw[iterate_succ_apply' (fullR hM t)]
      have hR:fullR hM t X=X-fullP hM t X:=eq_sub_of_add_eq ((add_comm _ _).trans (full_split hM t X))
      change (fullP hM t)^[a] (fullR hM t X)=_
      rw[hR]
      have hsub:=iterate_map_sub (fullP hM t : ScalarL2 M→+ScalarL2 M) a X (fullP hM t X)
      change (fullP hM t)^[a] (X-fullP hM t X)=(fullP hM t)^[a] X-(fullP hM t)^[a] (fullP hM t X) at hsub
      rw[←iterate_succ_apply] at hsub
      exact hsub
    rw[he]
    filter_upwards[ih a ha (by omega),ih (a+1) (by omega) (by omega),
      Lp.coeFn_sub ((fullP hM t)^[a] X) ((fullP hM t)^[a+1] X)] with q hqa hqa' hq
    rw[hq,Pi.sub_apply]
    refine (abs_sub _ _).trans ?_
    rw[pow_succ]
    linarith

end YauGap.Limit
