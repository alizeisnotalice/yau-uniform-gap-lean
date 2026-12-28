module
public import YauGap.Limit.SelectedCenterContacts

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Contacts Normalization YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}

/-- The real retained region has at least one small-radius point for
every sufficiently late index. In particular the global competitor
set used to define the weighted distance is nonempty. This does not
require the local gradient estimate, just actual §4.3 and positive
retention, since large-radius mass is O(σ). -/
theorem eventually_selected_center_competitors (P:SelectedPhysicalData M hM)(hn:2≤n)
    {K Λ c₀ δ B δ₀:ℝ}(hc₀:0<c₀)(hδ:0<δ)(hδ₀:0<δ₀)(hδ₁:δ₀≤1):
    ∀ᶠ i in atTop,∀D:ActualSelectedCenter P (show 0<n by omega) K Λ c₀ δ B i,
      (competitors ((P.filtered (show 0<n by omega)).M i) D.v).Nonempty:=by
  let Q:=P.filtered (show 0<n by omega)
  obtain ⟨C,ε,hC,hε,hNear⟩:=uniform_center_near_competitor n hn
    (α:=1024) (δ:=δ) (by norm_num) hδ hδ₀ hδ₁
  obtain ⟨W,hW,hLarge⟩:=physical_largeRadius_mass n hε
  have hS:Tendsto (fun i=>W*P.σ i) atTop (𝓝 0):=by
    simpa only[mul_zero] using P.sigma_zero.const_mul W
  filter_upwards[hS.eventually_lt_const (half_pos hc₀)] with i hi
  intro D
  let μ:=Q.area i
  letI:IsFiniteMeasure μ:=Q.area_finite i
  have hMass:c₀/2≤μ.real D.region:=D.region_retained_mass
  have hs:∃x∈D.region,Q.radius δ₀ i x<ε:=by
    by_contra! h
    have hSub:D.region⊆{q∈unitSphere n|ε≤Q.radius δ₀ i q}:=fun q hq=>
      ⟨(Q.hM i).2.2.1 q (D.region_subset_surface hq),h q hq⟩
    have hh:μ.real {q∈unitSphere n|ε≤Q.radius δ₀ i q}≤W*P.σ i:=
      hLarge (Q.hM i) (P.κ i) (P.hσ i) hδ₀
    exact (not_lt_of_ge (hMass.trans ((measureReal_mono hSub (measure_ne_top _ _)).trans hh))) hi
  obtain ⟨x,hx,hd⟩:=hs
  have hxS:‖x‖=1:=(Q.hM i).2.2.1 x (D.region_subset_surface hx)
  let p:sphere (0:E (n+2)) 1:=⟨x,mem_sphere_zero_iff_norm.mpr hxS⟩
  have hEq:Q.radius δ₀ i x=densityRadius (volumeSphereTraceMeasure (Q.M i)
    (ENNReal.ofReal (Q.κ i))) n (Q.σ i) δ₀ p:=physicalDensityRadius_eq_subtype (Q.hM i) _ _ _ p
  have hd':densityRadius (volumeSphereTraceMeasure (Q.M i) (ENNReal.ofReal (Q.κ i))) n (Q.σ i) δ₀ p≤ε:=
    hEq.ge.trans hd.le
  have hZ:D.Z.value p.val≤1-δ:=(D.region_margin hx).2.2
  obtain ⟨y,hy,hv,_⟩:=hNear (Q.hM i) (Q.hc i) (P.hκ i) (P.hσ i) D.hg D.hz D.Z
    D.resolvent_z D.range_Z (fun q hq hv=>D.g_eq_one hq hv) p hd' hZ
  exact ⟨y,hy,show (1/4:ℝ)≤D.v y from (by linarith [hv])⟩

/-- The lower weighted-distance bound on the wider region is valid
even at capped radii once the actual competitor set is nonempty.
Only the upper contact estimate needs d small. -/
theorem uniform_global_distance_lower {ρ L₁:ℝ}(hρ:0<ρ)(hρ1:ρ≤1)(hL₁:0≤L₁):
    ∃r>0,∀ {n:ℕ}{M:Set (E (n+2))}{c:Round n→Bool}
      {hM:Hypersurface M}{hc:GlobalSides (wall M) c}
      {a:E (n+2)→ℝ}{ha:ContDiff ℝ ∞ a}(A:ActualChamberExtension hM hc a ha)
      {x:E (n+2)}(hx:x∈unitSphere n){d:ℝ}(hd:0<d)(hd1:d≤1)
      (hV:1/4≤A.value x)(hGrad:∀s y,y∈region M c s→y∈ball x (ρ*d)→
        d*‖roundGradient (A.chambers s) y‖≤L₁)
      {v:E (n+2)→ℝ}(hv:ContinuousOn v M)(hvn:∀y∈M,v y≤1)
      {t L:ℝ}(ht:t≤1/16)(hL:0≤L)(hOut:∀y∉{y|a y<t},v y=0)
      (hNonempty:(competitors M v).Nonempty),r*d≤distance M v L x:=by
  obtain ⟨r,hr,_,hExcl⟩:=uniform_sublevel_local_exclusion hρ hρ1 hL₁
  refine ⟨r,hr,?_⟩
  intro n M c hM hc a ha A x hx d hd hd1 hV hGrad v hv hvn t L ht hL hOut hNonempty
  have hMargin:=hExcl A hx hd hd1 hV hGrad
  have hFar:=sublevel_excludes_positive_competitor ht hOut hMargin
  obtain ⟨y,hy,he,_⟩:=minimum hM.1 hv hNonempty L x
  rw[he]
  exact (hFar y hy.1 (by linarith[show 1/4≤v y from hy.2])).trans (chord_le_cost hL x y hy.2 (hvn y hy.1))

end YauGap.Limit
