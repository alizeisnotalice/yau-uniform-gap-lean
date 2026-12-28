module
public import YauGap.Rotation.ExponentialPoissonScalarWeak

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

theorem poissonScalar_continuous {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {f:Bool→V→ℝ}(hf:∀s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q)
    {a:V→ℝ}(hTrace:∀s,EqOn (f s) a M):
    Continuous (poissonScalarField M c f):=by
  classical
  let R(s:Bool):Set V:=YauGap.Separation.region M c s
  let F:=glueSphereRegions M c f
  have hF(s:Bool):EqOn F (f s) (closure (R s)):=by
    intro q hq
    rw [hc.region_closure hM s] at hq
    rcases hq with hq|hq
    · exact eqOn_glueSphereRegions f s hq
    · have hNot:q∉R false:=fun h=>((YauGap.Separation.region_subset M c false) h).2 hq
      unfold F glueSphereRegions
      rw [piecewise_eq_of_notMem _ _ _ hNot,hTrace true hq,hTrace s hq]
  have hC(s:Bool):ContinuousOn F (closure (R s)):=
    (show ContinuousOn (f s) (closure (R s)) from fun q hq=>(hf s q hq).continuousAt.continuousWithinAt).congr (hF s)
  have hU:sphere (0:V) 1⊆closure (R false)∪closure (R true):=by
    intro q hq
    by_cases hm:q∈M
    · left
      rw [hc.region_closure hM false]
      exact Or.inr hm
    · have he:q∈R false∪R true:=by
        change q∈YauGap.Separation.region M c false∪YauGap.Separation.region M c true
        rw [YauGap.Separation.region_union]
        exact ⟨hq,hm⟩
      exact he.elim (fun h=>Or.inl (subset_closure h)) (fun h=>Or.inr (subset_closure h))
  exact continuousOn_univ.mp (((hC false).union_of_isClosed (hC true) isClosed_closure isClosed_closure).mono hU |>.comp
      continuous_subtypeVal.continuousOn (fun x _=>x.property))

end YauGap.Rotation
