module

public import YauGap.Frequency.ComplementAbsorption
public import YauGap.Sampling.LocalAbsorptionSphereRepresentative
public import YauGap.Contacts.Support

@[expose] public noncomputable section

open scoped ContDiff ENNReal Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Contacts YauGap.Normal

/-- A center of the retained region is necessarily close to a genuine
positive Dirichlet competitor. This test uses the canonical Z representative
on the sphere and its actual common trace, not an ambient a.e. replacement.
All constants are fixed before the hypersurface. -/
theorem uniform_center_near_competitor (n:ℕ)(hn:2≤n){α δ d₀:ℝ}
    (hα:0<α)(hδ:0<δ)(hd₀:0<d₀)(hd₁:d₀≤1):
    ∃C ε:ℝ,0<C∧0<ε∧
      ∀{M:Set (E (n+2))}(hM:Hypersurface M){c:Round n→Bool}
        (hc:GlobalSides (wall M) c){κ σ:ℝ}(hκ:0<κ)(hσ:0<σ)
        {g z v:E (n+2)→ℝ}(hg:ContDiff ℝ ∞ g)(hz:ContDiff ℝ ∞ z)
        (Z:ActualChamberExtension hM hc z hz)
        (hP:surfaceL2 hM z hz.continuous=fullP hM (α*σ/κ) (surfaceL2 hM g hg.continuous))
        (hZ:∀y∈unitSphere n,Z.value y∈Icc (0:ℝ) 1)
        (hCut:∀y∈M,v y≤1/2→g y=1)
        (x:sphere (0:E (n+2)) 1),
      let d:=densityRadius (volumeSphereTraceMeasure M (ENNReal.ofReal κ)) n σ d₀ x
      d≤ε → Z.value x.val≤1-δ →
      ∃ y∈M,1/2≤v y∧dist x.val y≤C*d:=by
  obtain ⟨C,ε,hC,hε,hAbs⟩:=localAbsorption_sphere_representative n hn
    (inv_pos.mpr hα) hδ hd₀ hd₁
  refine ⟨C,ε,hC,hε,?_⟩
  intro M hM c hc κ σ hκ hσ g z v hg hz Z hP hZ hCut x d hd hMargin
  by_contra! hNone
  have hOne:EqOn g (fun _=>1) (M∩ball x.val (C*d)):=by
    intro y hy
    apply hCut y hy.1
    by_contra! hgt
    have hfar:=hNone y hy.1 hgt.le
    exact (not_lt_of_ge (mem_ball.mp hy.2).le) (by simpa only[dist_comm] using hfar)
  have hDist:localAbsorptionDistribution (ENNReal.ofReal κ • surfaceMeasure M) (α⁻¹/σ)
      (ball x.val (C*d)) (fun y=>1-Z.value y):=by
    intro φ hφ hSupp
    have he:=Frequency.one_sub_resolvent_local_absorption hM hc hg hz Z hκ hσ hα hP
      (ball x.val (C*d)) hOne hφ hSupp
    rw[show α⁻¹/σ=(α*σ)⁻¹ by rw[div_eq_mul_inv,mul_inv_rev, mul_comm]]
    exact he
  have hCont:ContinuousOn (fun y=>1-Z.value y) (unitSphere n):=continuousOn_const.sub Z.continuousOn_value
  have hB (y:E (n+2))(hy:y∈unitSphere n):0≤1-Z.value y∧1-Z.value y≤1:=
    ⟨sub_nonneg.mpr (hZ y hy).2,sub_le_self _ (hZ y hy).1⟩
  have hSmall:=hAbs hM (ENNReal.ofReal κ) ENNReal.ofReal_ne_top hσ x hd
    (fun y=>1-Z.value y) hCont hB hDist
  linarith

/-- The lower contact distance follows from genuine local exclusion of
the sublevel, independent of a cap or any global mass upper bound. -/
theorem sublevel_excludes_positive_competitor {n:ℕ}{M:Set (E (n+2))}
    {f v:E (n+2)→ℝ}{t r:ℝ}{x:E (n+2)}
    (ht:t≤1/16)(hOut:∀y∉{y|f y<t},v y=0)
    (hMargin:∀y∈M,dist x y<r→1/8≤f y):
    ∀ y∈M,0<v y → r≤dist x y:=by
  intro y hy hv
  by_contra! h
  have hf:=hMargin y hy h
  have hn:y∉{y|f y<t}:=by
    change ¬f y<t
    linarith
  rw[hOut y hn] at hv
  exact (lt_irrefl 0) hv

end YauGap.Limit
