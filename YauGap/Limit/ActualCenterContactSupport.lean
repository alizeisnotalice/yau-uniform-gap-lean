module

public import YauGap.Limit.ActualCenterCompetitor
public import YauGap.Limit.ActualCenterRegion

@[expose] public noncomputable section

open scoped ContDiff ENNReal Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Contacts YauGap.Normal

/-- On a true regular sublevel solution, the v>0 contact chart has the
actual local smoothness and lower Laplacian supplied by its own Dirichlet
equation. This is independent of the evaluation/rotated surface. -/
theorem sublevel_contact_regularity {n:ℕ}{M:Set (E (n+2))}(hM:Hypersurface M)
    {f v F:E (n+2)→ℝ}(hf:ContDiff ℝ ∞ f)(hF:ContDiff ℝ ∞ F)
    {t Λ:ℝ}(hΛ:0≤Λ)
    (hIn:∀x∈{x|f x<t},v x=F x)(hOut:∀x∉{x|f x<t},v x=0)
    (hRange:∀x∈M,v x∈Icc (0:ℝ) 1)
    (hEq:∀U X,Patch M U X→∀y∈U,X y∈{x|f x<t}→localLaplacian X (v∘X) y=Λ*(v (X y)-1)):
    ∀ U X,Patch M U X→∀ y∈U,0<v (X y) →
      ContDiffAt ℝ ∞ (v∘X) y∧-Λ≤localLaplacian X (v∘X) y:=by
  intro U X hX y hy hv
  have hO:IsOpen {x|f x<t}:=isOpen_lt hf.continuous continuous_const
  have ho:X y∈{x|f x<t}:=by
    by_contra h
    rw[hOut (X y) h] at hv
    exact (lt_irrefl 0) hv
  have hEqF:(v∘X)=ᶠ[𝓝 y] F∘X:=by
    filter_upwards[(hX.2.1.continuousOn.continuousAt (hX.1.mem_nhds hy)).tendsto
      (hO.mem_nhds ho)] with z hz
    exact hIn _ hz
  refine ⟨(hF.contDiffAt.comp y (hX.2.1.contDiffAt (hX.1.mem_nhds hy))).congr_of_eventuallyEq hEqF,?_⟩
  rw[hEq U X hX y hy ho]
  nlinarith[mul_nonneg hΛ hv.le]

/-- Exact uniform weighted-contact estimates and smooth upper support
on every evaluation hypersurface (including any rotation). The radius
constants and weight are chosen before any hypersurface, and the contact
function is the one just constructed on the original geometric sublevel.
Only the true local margin and nearby competitor facts are needed. -/
theorem uniform_actual_sublevel_contacts (n:ℕ)(hn:0<n){c C:ℝ}(hc:0<c)(hC:0<C):
    ∃L ε:ℝ,0<L∧0<ε∧
    ∀{M M':Set (E (n+2))}(hM:Hypersurface M)(hM':Hypersurface M')
      {f v F:E (n+2)→ℝ}(hf:ContDiff ℝ ∞ f)(hF:ContDiff ℝ ∞ F)
      (hv:ContinuousOn v M){t Λ:ℝ}(ht:t≤1/16)(hΛ:0≤Λ)
      (hIn:∀x∈{x|f x<t},v x=F x)(hOut:∀x∉{x|f x<t},v x=0)
      (hRange:∀x∈M,v x∈Icc (0:ℝ) 1)
      (hEq:∀U X,Patch M U X→∀y∈U,X y∈{x|f x<t}→localLaplacian X (v∘X) y=Λ*(v (X y)-1))
      (U:Set (E n))(X:E n→E (n+2))(hX:Patch M' U X)(a:E n)(ha:a∈U)
      (d:ℝ)(hd:0<d)(hεd:d<ε)
      (hMargin:∀y∈M,dist (X a) y<c*d→1/8≤f y)
      (hNear:∃y∈M,1/2≤v y∧dist (X a) y≤C*d),
      c*d≤distance M v L (X a)∧distance M v L (X a)≤C*Real.exp (3*L/4)*d∧
      (∀x y,|distance M v L x-distance M v L y|≤Real.exp L*dist x y)∧
      (∃J:E n→ℝ,ContDiffAt ℝ ∞ J a ∧ J a=Real.log (distance M v L (X a)) ∧
        (∀ᶠ z in 𝓝 a,Real.log (distance M v L (X z))≤J z)∧
        contract X a J-fderiv ℝ J a (tangentCoordinate X a (contract X a X))≤
          1+2*L*Λ-contactCoercivity n L*contactGradientSq X a J):=by
  obtain ⟨L,hL,hAdm⟩:=admissible_contacts (X:=E (n+2)) hc hC
  let ε:=1/(C*Real.exp (3*L/4))
  refine ⟨L,ε,hL,by positivity,?_⟩
  intro M M' hM hM' f v F hf hF hv t Λ ht hΛ hIn hOut hRange hEq U X hX a ha d hd hdε hMargin hNear
  have hExcl:=sublevel_excludes_positive_competitor ht hOut hMargin
  obtain ⟨⟨y,hy,he⟩,hl,hu,hContact⟩:=hAdm L le_rfl M v (X a) d hM.1 hv
    (fun y hy=>(hRange y hy).2) hd hExcl hNear
  obtain ⟨hRim,_,hShort⟩:=hContact y hy he
  have hReg:=sublevel_contact_regularity hM hf hF hΛ hIn hOut hRange hEq
  refine ⟨hl,hu,distance_lipschitz hM.1 hv ⟨y,hy⟩ hL.le,?_⟩
  exact weighted_distance_upper_support hM hM' hn v hv (fun y hy=>hRange y hy)
    hL hΛ (fun U X hX z hz hv=>(hReg U X hX z hz hv).1)
    (fun U X hX z hz hv=>(hReg U X hX z hz hv).2)
    hX ha hy.1 hRim he ((mul_pos hc hd).trans_le hl) (hShort 1 hdε).le

end YauGap.Limit
