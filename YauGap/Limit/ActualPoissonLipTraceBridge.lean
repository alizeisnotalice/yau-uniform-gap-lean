module
public import YauGap.Limit.ActualPoissonLipGraph
public import YauGap.Limit.ActualPoissonH1Weak
public import YauGap.Limit.ActualPoissonH1Hessian

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal NNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent

namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

/-- Equality on the true hypersurface, not ambient-a.e. equality, is
sufficient to identify the actual Sobolev trace graph. -/
theorem actualLipschitzGraph_eqOn (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {f g:V→ℝ}{K L:ℝ≥0}(hf:LipschitzOnWith K f (unitSphere n))
    (hg:LipschitzOnWith L g (unitSphere n))(he:EqOn f g M):
    actualLipschitzGraph hM hc f hf=actualLipschitzGraph hM hc g hg:=by
  apply actualLipschitzGraph_eq_of_value hM hc hg
  refine (actualLipschitzGraph_ae hM hc hf).1.trans ?_
  filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with x hx
  exact he hx

theorem actualLipschitzGraph_eq_smooth_on_surface
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {f b:V→ℝ}{K:ℝ≥0}(hf:LipschitzOnWith K f (unitSphere n))
    (hb:ContDiff ℝ ∞ b)(he:EqOn f b M):
    actualLipschitzGraph hM hc f hf=smoothGraphVector hM b hb:=by
  symm
  apply actualLipschitzGraph_eq_of_value hM hc hf
  refine (surfaceL2_ae hM b hb.continuous).trans ?_
  filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with x hx
  exact (he hx).symm

/-- The independently constructed Lipschitz graph yields precisely the
smooth source's canonical regular fields when the physical traces agree. -/
theorem actualPoissonH1_fields_eq_smooth_on_surface
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {f b:V→ℝ}{K:ℝ≥0}(hf:LipschitzOnWith K f (unitSphere n))
    (hb:ContDiff ℝ ∞ b)(he:EqOn f b M):
    let B:=actualLipschitzGraph hM hc f hf;
    actualPoissonH1TN hM hc hn B=actualCanonicalTensorN hM hc hn b hb ∧
    actualPoissonH1PN hM B=actualCanonicalPN hM b hb ∧
    actualPoissonH1JN hM B=actualCanonicalJN hM b hb ∧
    actualPoissonH1BN hM B=normalizedSurfaceL2 hM (surfaceL2 hM b hb.continuous) ∧
    spherePoissonCompensation B.val.fst=(∫q,b q∂surfaceMeasure M)/(sphereVolume n).real univ:=by
  dsimp only
  rw [actualLipschitzGraph_eq_smooth_on_surface hM hc hf hb he]
  refine ⟨?_,rfl,rfl,rfl,actualPoissonCompensation_smooth hM hb⟩
  unfold actualPoissonH1TN actualCanonicalTensorN
  rw [actualPoissonH1T_smooth hM hc hn hb]

end YauGap.Limit
