module
public import YauGap.Limit.ChamberMaximum

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Regularity

variable {n:ℕ}{M:Set (E (n+2))}{c:Round n→Bool}
  {hM:Hypersurface M}{hc:GlobalSides (wall M) c}

namespace ActualChamberExtension

/-- Linearity for the actual Dirichlet lifts, using the original Hilbert
variationalLift continuous linear map, not independent harmonic representatives. -/
def add {a b:E (n+2)→ℝ}{ha:ContDiff ℝ ∞ a}{hb:ContDiff ℝ ∞ b}
    (A:ActualChamberExtension hM hc a ha)(B:ActualChamberExtension hM hc b hb):
    ActualChamberExtension hM hc (fun x=>a x+b x) (ha.add hb) where
  chambers s:=fun q=>A.chambers s q+B.chambers s q
  smooth s:=(A.smooth s).add (B.smooth s)
  rep s:=by
    have he:harmonicSideJet (region M c s) (fun x=>a x+b x) (ha.add hb)=
        harmonicSideJet (region M c s) a ha+harmonicSideJet (region M c s) b hb:=by
      unfold harmonicSideJet
      rw[sideJetL2_add ha hb,map_add]
    rw[he]
    filter_upwards[A.rep s,B.rep s,Lp.coeFn_add
      (harmonicSideJet (region M c s) a ha) (harmonicSideJet (region M c s) b hb)] with q hA hB hq
    rw[hq,Pi.add_apply,map_add,hA,hB]

def scale {a:E (n+2)→ℝ}{ha:ContDiff ℝ ∞ a}
    (A:ActualChamberExtension hM hc a ha)(t:ℝ):
    ActualChamberExtension hM hc (fun x=>t*a x) (contDiff_const.mul ha) where
  chambers s:=fun q=>t*A.chambers s q
  smooth s:=contDiff_const.mul (A.smooth s)
  rep s:=by
    have he:harmonicSideJet (region M c s) (fun x=>t*a x) (contDiff_const.mul ha)=
        t • harmonicSideJet (region M c s) a ha:=by
      unfold harmonicSideJet
      rw[sideJetL2_const_mul _ t,map_smul]
    rw[he]
    filter_upwards[A.rep s,Lp.coeFn_smul t (harmonicSideJet (region M c s) a ha)] with q hA hq
    rw[hq,Pi.smul_apply,map_smul,hA,smul_eq_mul]

theorem value_add {a b:E (n+2)→ℝ}{ha:ContDiff ℝ ∞ a}{hb:ContDiff ℝ ∞ b}
    (A:ActualChamberExtension hM hc a ha)(B:ActualChamberExtension hM hc b hb)(q:E (n+2)):
    (A.add B).value q=A.value q+B.value q:=by
  classical
  by_cases h:q∈region M c false
  · simp[value,glueSphereRegions,h,add]
  · simp[value,glueSphereRegions,h,add]

theorem value_scale {a:E (n+2)→ℝ}{ha:ContDiff ℝ ∞ a}
    (A:ActualChamberExtension hM hc a ha)(t:ℝ)(q:E (n+2)):
    (A.scale t).value q=t*A.value q:=by
  classical
  by_cases h:q∈region M c false
  · simp[value,glueSphereRegions,h,scale]
  · simp[value,glueSphereRegions,h,scale]

theorem nonnegative_trace {a:E (n+2)→ℝ}{ha:ContDiff ℝ ∞ a}
    (A:ActualChamberExtension hM hc a ha)(hA:∀q∈M,0≤a q):
    ∀q∈unitSphere n,0≤A.value q:=by
  obtain ⟨x,hx,hMax⟩:=hM.1.exists_isMaxOn hM.2.1.nonempty ha.continuous.continuousOn
  exact fun q hq=>(A.range_of_trace_range (lo:=0) (hi:=a x) (fun y hy=>⟨hA y hy,hMax hy⟩) q hq).1

/-- Positivity/monotonicity is genuine pointwise on the closed sphere
from comparison of the actual smooth traces on the original interface. -/
theorem mono_of_trace {a b:E (n+2)→ℝ}{ha:ContDiff ℝ ∞ a}{hb:ContDiff ℝ ∞ b}
    (A:ActualChamberExtension hM hc a ha)(B:ActualChamberExtension hM hc b hb)
    (hAB:∀q∈M,a q≤b q):
    ∀q∈unitSphere n,A.value q≤B.value q:=by
  let C:=B.add (A.scale (-1))
  have hC:=C.nonnegative_trace (fun q hq=>by change 0≤b q+(-1)*a q;linarith[hAB q hq])
  intro q hq
  have h:=hC q hq
  change 0≤(B.add (A.scale (-1))).value q at h
  rw[value_add,value_scale] at h
  linarith

theorem abs_le_of_trace {a b:E (n+2)→ℝ}{ha:ContDiff ℝ ∞ a}{hb:ContDiff ℝ ∞ b}
    (A:ActualChamberExtension hM hc a ha)(B:ActualChamberExtension hM hc b hb)
    (hAB:∀q∈M,|a q|≤b q):
    ∀q∈unitSphere n,|A.value q|≤B.value q:=by
  intro q hq
  have h1:=A.mono_of_trace B (fun y hy=>(le_abs_self _).trans (hAB y hy)) q hq
  have h2:=(A.scale (-1)).mono_of_trace B (fun y hy=>by
    change (-1)*a y≤b y
    linarith[neg_le_abs (a y),hAB y hy]) q hq
  rw[value_scale] at h2
  exact abs_le.mpr ⟨by linarith,h1⟩

end ActualChamberExtension
end YauGap.Limit
