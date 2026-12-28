module
public import YauGap.Limit.ActualMajorantChambers

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:Set (E (n+2))}{c:Round n→Bool}

/-- Two genuine smooth nonnegative inputs with difference h and sum K,
when K is the already selected smooth majorant of |h|. No new choice
of physical sublevel or area scale is involved. -/
def smoothMajorantPart (h K:SmoothPhysicalTrace n)(b:Bool):SmoothPhysicalTrace n:=
  ⟨fun x=>(K.value x+(if b then 1 else -1)*h.value x)/2,
    (K.smooth.add (contDiff_const.mul h.smooth)).div_const 2⟩

theorem smoothMajorantPart_nonneg (h K:SmoothPhysicalTrace n)
    (hK:∀x∈M,|h.value x|≤K.value x)(b:Bool):
    ∀x∈M,0≤(smoothMajorantPart h K b).value x∧(smoothMajorantPart h K b).value x≤K.value x:=by
  intro x hx
  have hB:=abs_le.mp (hK x hx)
  cases b <;> dsimp[smoothMajorantPart] <;> constructor <;> linarith

theorem smoothMajorantPart_difference (hM:Hypersurface M)(h K:SmoothPhysicalTrace n):
    (smoothMajorantPart h K true).vec hM-(smoothMajorantPart h K false).vec hM=h.vec hM:=by
  unfold SmoothPhysicalTrace.vec
  rw[←surfaceL2_sub hM (smoothMajorantPart h K true).smooth.continuous
    (smoothMajorantPart h K false).smooth.continuous]
  apply surfaceL2_congr hM _ h.smooth.continuous
  exact Eventually.of_forall fun q=>by simp[smoothMajorantPart];ring

theorem smoothMajorantPart_power_domination (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    (hn:0<n){t:ℝ}(ht:0<t)(h K:SmoothPhysicalTrace n)
    (hK:∀q∈M,|h.value q|≤K.value q)(b:Bool)(j:ℕ):
    ∀q∈unitSphere n,(positivePowerChamber hM hc hn ht (smoothMajorantPart h K b) j).value q≤
      (positivePowerChamber hM hc hn ht K j).value q:=by
  let U:=smoothMajorantPart h K b
  have h0:=smoothMajorantPart_nonneg h K hK b
  have hAbs:∀ᵐ q∂surfaceMeasure M,|U.vec hM q|≤K.vec hM q:=by
    filter_upwards[surfaceL2_ae hM U.value U.smooth.continuous,
      surfaceL2_ae hM K.value K.smooth.continuous,ae_restrict_mem hM.1.measurableSet] with q hU hKv hq
    change |U.vec hM q|≤K.vec hM q
    rw[show U.vec hM q=U.value q from hU,show K.vec hM q=K.value q from hKv,
      abs_of_nonneg (h0 q hq).1]
    exact (h0 q hq).2
  have h:=fullP_iteration_abs_domination hM ht hAbs j
  let A:=positivePowerTrace hM hn ht U j
  let B:=positivePowerTrace hM hn ht K j
  rw[←SmoothPhysicalTrace.vec_resolvent_iterate hM hn ht j U,
    ←SmoothPhysicalTrace.vec_resolvent_iterate hM hn ht j K] at h
  have hTrace:∀q∈M,A.value q≤B.value q:=by
    apply continuous_surface_le_of_ae hM A.smooth.continuous B.smooth.continuous
    filter_upwards[h,surfaceL2_ae hM A.value A.smooth.continuous,
      surfaceL2_ae hM B.value B.smooth.continuous] with q hq hA hB
    exact (show A.value q=A.vec hM q from hA.symm).le.trans
      ((le_abs_self _).trans (hq.trans (show B.vec hM q=B.value q from hB).le))
  exact (positivePowerChamber hM hc hn ht U j).mono_of_trace
    (positivePowerChamber hM hc hn ht K j) hTrace

/-- Signed powers are actual differences of the two smooth positive
families. Both value and one-sided gradient refer to the same canonical
representatives. -/
theorem signedPower_gradient_decomposition (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    (hn:0<n){t:ℝ}(ht:0<t)(h K:SmoothPhysicalTrace n)(j:ℕ)
    (s:Bool){q:E (n+2)}(hq:q∈region M c s):
    roundGradient ((positivePowerChamber hM hc hn ht h j).chambers s) q=
      roundGradient ((positivePowerChamber hM hc hn ht (smoothMajorantPart h K true) j).chambers s) q-
      roundGradient ((positivePowerChamber hM hc hn ht (smoothMajorantPart h K false) j).chambers s) q:=by
  let A:=positivePowerChamber hM hc hn ht h j
  let B:=positivePowerChamber hM hc hn ht (smoothMajorantPart h K true) j
  let C:=positivePowerChamber hM hc hn ht (smoothMajorantPart h K false) j
  let D:=B.add (C.scale (-1))
  let a:=positivePowerTrace hM hn ht h j
  let b:=positivePowerTrace hM hn ht (smoothMajorantPart h K true) j
  let c₁:=positivePowerTrace hM hn ht (smoothMajorantPart h K false) j
  have hVec:surfaceL2 hM (fun q=>b.value q+(-1)*c₁.value q)
      (b.smooth.add (contDiff_const.mul c₁.smooth)).continuous=a.vec hM:=by
    rw[surfaceL2_add hM b.smooth.continuous (contDiff_const.mul c₁.smooth).continuous,
      surfaceL2_mul hM c₁.smooth.continuous]
    change b.vec hM+(-1:ℝ)•c₁.vec hM=a.vec hM
    rw[neg_one_smul,show b.vec hM=(fullP hM t)^[j] ((smoothMajorantPart h K true).vec hM)
      from SmoothPhysicalTrace.vec_resolvent_iterate hM hn ht j _,
      show c₁.vec hM=(fullP hM t)^[j] ((smoothMajorantPart h K false).vec hM)
      from SmoothPhysicalTrace.vec_resolvent_iterate hM hn ht j _,
      show a.vec hM=(fullP hM t)^[j] (h.vec hM) from SmoothPhysicalTrace.vec_resolvent_iterate hM hn ht j h,
      ←sub_eq_add_neg]
    have he:=iterate_map_sub (fullP hM t:ScalarL2 M→+ScalarL2 M) j
      ((smoothMajorantPart h K true).vec hM) ((smoothMajorantPart h K false).vec hM)
    change (fullP hM t)^[j] ((smoothMajorantPart h K true).vec hM-
      (smoothMajorantPart h K false).vec hM)=_ at he
    rw[smoothMajorantPart_difference hM h K] at he
    exact he.symm
  have hTr:EqOn a.value (fun q=>b.value q+(-1)*c₁.value q) M:=
    eqOn_of_surfaceL2_eq hM a.smooth.continuous _ hVec.symm
  rw[A.grad_eq_of_trace D hTr s hq]
  change roundGradient (fun x=>B.chambers s x+(-1)*C.chambers s x) q=_
  rw[ActualChamberExtension.roundGradient_add_smooth (B.smooth s) (contDiff_const.mul (C.smooth s)),
    ActualChamberExtension.roundGradient_scale_smooth (C.smooth s),neg_one_smul,←sub_eq_add_neg]

end YauGap.Limit
