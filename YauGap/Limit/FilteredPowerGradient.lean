module
public import YauGap.Limit.SignedPowerGradient

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:Set (E (n+2))}{c:Round n→Bool}

/-- The recursive binomial expansion, using the actual P-powers as its
constant row. Each next residual factor is a difference of adjacent
columns; this preserves the exact original full normal operator. -/
def residualPowerTrace (hM:Hypersurface M)(hn:0<n){t:ℝ}(ht:0<t)
    (h:SmoothPhysicalTrace n):ℕ→ℕ→SmoothPhysicalTrace n
  | 0,a=>positivePowerTrace hM hn ht h a
  | b+1,a=>(residualPowerTrace hM hn ht h b a).difference
      (residualPowerTrace hM hn ht h b (a+1))

theorem residualPowerTrace_vec (hM:Hypersurface M)(hn:0<n){t:ℝ}(ht:0<t)
    (h:SmoothPhysicalTrace n)(b a:ℕ):
    (residualPowerTrace hM hn ht h b a).vec hM=
      (fullP hM t)^[a] ((fullR hM t)^[b] (h.vec hM)):=by
  induction b generalizing a with
  | zero=>exact SmoothPhysicalTrace.vec_resolvent_iterate hM hn ht a h
  | succ b ih=>
    rw[residualPowerTrace,SmoothPhysicalTrace.vec_difference hM,ih,ih]
    let X:=(fullR hM t)^[b] (h.vec hM)
    have hX:fullR hM t X=X-fullP hM t X:=eq_sub_of_add_eq ((add_comm _ _).trans (full_split hM t X))
    rw[iterate_succ_apply' (fullR hM t)]
    change (fullP hM t)^[a] X-(fullP hM t)^[a+1] X=(fullP hM t)^[a] (fullR hM t X)
    rw[hX]
    have he:=iterate_map_sub (fullP hM t:ScalarL2 M→+ScalarL2 M) a X (fullP hM t X)
    change (fullP hM t)^[a] (X-fullP hM t X)=(fullP hM t)^[a] X-
      (fullP hM t)^[a] (fullP hM t X) at he
    rw[←iterate_succ_apply] at he
    exact he.symm

/-- Genuine local gradient of a residual polynomial, in terms of the
actual one-sided gradients of the positive power families. The local
analytic bounds are supplied by §4.2; this lemma only conducts the
exact operator and smooth chamber algebra. -/
theorem residualPower_gradient_bound (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    (hn:0<n){t:ℝ}(ht:0<t)(h:SmoothPhysicalTrace n){l u:ℕ}
    (s:Bool){q:E (n+2)}(hq:q∈region M c s){L:ℝ}
    (hL:∀j∈Finset.Icc l u,‖roundGradient ((positivePowerChamber hM hc hn ht h j).chambers s) q‖≤L):
    ∀ b a:ℕ,l≤a→a+b≤u→
      ∀ A:ActualChamberExtension hM hc (residualPowerTrace hM hn ht h b a).value
        (residualPowerTrace hM hn ht h b a).smooth,
      ‖roundGradient (A.chambers s) q‖≤(2:ℝ)^b*L:=by
  intro b
  induction b with
  | zero=>
    intro a ha hu A
    have hEq:=A.grad_eq_of_trace (positivePowerChamber hM hc hn ht h a) (by intro x hx;rfl) s hq
    rw[hEq,pow_zero,one_mul]
    exact hL a (Finset.mem_Icc.mpr ⟨ha,by simpa using hu⟩)
  | succ b ih=>
    intro a ha hu A
    let U:=residualPowerTrace hM hn ht h b a
    let V:=residualPowerTrace hM hn ht h b (a+1)
    obtain ⟨B⟩:=exists_actualChamberExtension hM hc U.smooth
    obtain ⟨C⟩:=exists_actualChamberExtension hM hc V.smooth
    let D:=B.add (C.scale (-1))
    have hTr:EqOn (residualPowerTrace hM hn ht h (b+1) a).value
      (fun x=>U.value x+(-1)*V.value x) M:=by
        intro x hx
        change U.value x-V.value x=U.value x+(-1)*V.value x
        ring
    have hB:=ih a ha (by omega) B
    have hC:=ih (a+1) (by omega) (by omega) C
    rw[A.grad_eq_of_trace D hTr s hq]
    change ‖roundGradient (fun x=>B.chambers s x+(-1)*C.chambers s x) q‖≤_
    rw[ActualChamberExtension.roundGradient_add_smooth (B.smooth s) (contDiff_const.mul (C.smooth s)),
      ActualChamberExtension.roundGradient_scale_smooth (C.smooth s),neg_one_smul,←sub_eq_add_neg]
    exact (norm_sub_le _ _).trans ((add_le_add hB hC).trans_eq (by rw[pow_succ];ring))

theorem physicalFilter_gradient_bound (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    (hn:0<n){t:ℝ}(ht:0<t)(h:SmoothPhysicalTrace n){l u p a b:ℕ}(ha:l≤a)(hu:a+b≤u)
    (s:Bool){q:E (n+2)}(hq:q∈region M c s){L:ℝ}
    (hL:∀j∈Finset.Icc l u,‖roundGradient ((positivePowerChamber hM hc hn ht h j).chambers s) q‖≤L)
    (A:ActualChamberExtension hM hc (physicalFilter hM hn ht p a b h).value
      (physicalFilter hM hn ht p a b h).smooth):
    ‖roundGradient (A.chambers s) q‖≤(4:ℝ)^p*(2:ℝ)^b*L:=by
  let U:=residualPowerTrace hM hn ht h b a
  obtain ⟨B⟩:=exists_actualChamberExtension hM hc U.smooth
  let C:=B.scale ((4:ℝ)^p)
  have he:surfaceL2 hM (physicalFilter hM hn ht p a b h).value
      (physicalFilter hM hn ht p a b h).smooth.continuous=
    surfaceL2 hM (fun q=>(4:ℝ)^p*U.value q) (contDiff_const.mul U.smooth).continuous:=by
    rw[surfaceL2_mul hM U.smooth.continuous]
    change (physicalFilter hM hn ht p a b h).vec hM=(4:ℝ)^p•U.vec hM
    rw[physicalFilter_vec,residualPowerTrace_vec]
    rfl
  have hTr:=eqOn_of_surfaceL2_eq hM (physicalFilter hM hn ht p a b h).smooth.continuous
    (contDiff_const.mul U.smooth).continuous he
  rw[A.grad_eq_of_trace C hTr s hq]
  change ‖roundGradient (fun x=>(4:ℝ)^p*B.chambers s x) q‖≤_
  rw[ActualChamberExtension.roundGradient_scale_smooth (B.smooth s),norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0≤(4:ℝ)^p)]
  exact (mul_le_mul_of_nonneg_left (residualPower_gradient_bound hM hc hn ht h s hq hL b a ha hu B)
    (by positivity)).trans_eq (by ring)

end YauGap.Limit
