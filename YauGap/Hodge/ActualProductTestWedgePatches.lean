module
public import YauGap.Hodge.ActualProductTestWedgeDistanceBridge
public import YauGap.Rotation.ProjectorVariableActualPatchCover

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit YauGap.Normalization
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators NNReal Classical
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs}{hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ}{L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}(T:ActualSpatialContactFamily G a C Lc ε)

/-- The literal source restriction for one enlarged patch. -/
def actualProductWedgePatchSource (ρ:ℝ)(i:ℕ)(j:ℤ)(x:V):Set V:=
  support (T.F.chi i j)∩closedBall x (2*ρ*T.F.r i j)

/-- The output mask changes no gradient on the actual smaller patch. -/
def actualProductWedgePatchOutput (ρ A:ℝ)(i:ℕ)(hi:G.N ≤ i)(j:ℤ)(x:V):Set V:=
  actualProductAlphaOutput T A i hi j∩ball x (ρ*T.F.r i j)

def actualProductWedgePatchVector (ρ A:ℝ)(i:ℕ)(hi:G.N ≤ i)(j:ℤ)(x:V)(l:Fin 5):V→V:=
  (ball x (ρ*T.F.r i j)).indicator (actualProductAlphaVector T A i hi j l)

/-- All compensation is local to the same actual center. No single
small-density factor is substituted for an entire scale. -/
structure ActualProductWedgePatches (i:ℕ)(hi:G.N ≤ i)(ρ τ C₁:ℝ) where
  centers : ℤ→Finset V
  density : ℤ→V→ℝ
  center_mem : ∀j∈T.F.I i,∀x∈centers j,x∈unitSphere n∩support (T.F.chi i j)
  cover : ∀j∈T.F.I i,unitSphere n∩support (T.F.chi i j)⊆⋃x∈centers j,ball x (ρ*T.F.r i j)
  overlap_local : ∀j∈T.F.I i,∀y:V,((centers j).filter (fun x=>y∈closedBall x (3*ρ*T.F.r i j))).card≤(21:ℕ)^(n+2)
  wide_one : ∀j∈T.F.I i,∀x∈centers j,∀y∈closedBall x (3*ρ*T.F.r i j)∩unitSphere n,T.F.A i j y=1
  density_eq : ∀j∈T.F.I i,∀x∈centers j,
    density j x=(localNormalizedTrace (ENNReal.ofReal ((P.filtered hn).σ i)⁻¹•(P.filtered hn).area i) x
      (τ*((P.filtered hn).radius cap i x)) univ).toReal
  density_range : ∀j∈T.F.I i,∀x∈centers j,0≤density j x∧density j x≤C₁
  growth : ∀j∈T.F.I i,∀x∈centers j,∀y∈closedBall x (3*ρ*T.F.r i j)∩unitSphere n,
    ∀h:ℝ,0<h→h≤3*ρ*T.F.r i j→
      ((P.filtered hn).area i).real (closedBall y h)≤C₁*((P.filtered hn).σ i/T.F.r i j)*h^n∧
      ((P.filtered hn).area i).real (closedBall y h)≤C₁*density j x*((P.filtered hn).σ i/T.F.r i j)*h^n
  charge : ∀j∈T.F.I i,∀x∈centers j,∀y∈closedBall x (3*ρ*T.F.r i j)∩(P.filtered hn).M i,
    (G.D i hi).g y=1 ∧ density j x*|(G.H i).charge.value y|≤C₁
  gradient : ∀j∈T.F.I i,∀x∈centers j,∀(s:Bool)(y:V),
    y∈region ((P.filtered hn).M i) ((P.filtered hn).c i) s→
    y∈closedBall x (3*ρ*T.F.r i j)→
      T.F.r i j*‖roundGradient (((P.filtered hn).A i).chambers s) y‖≤C₁∧
      T.F.r i j*‖roundGradient (((P.filtered hn).B i).chambers s) y‖≤C₁∧
      T.F.r i j*‖roundGradient ((G.H i).A.chambers s) y‖≤C₁∧
      T.F.r i j*‖roundGradient ((G.D i hi).Z.chambers s) y‖≤C₁

/-- Genuine finite patch refinement at a fixed small physical fraction
of the original dyadic scale, with a single actual local density for
all constituents of the positive H field. -/
theorem actualProduct_wedge_patches_exists (hn2:2≤n)(ha:0<a)(hC:0<C)(hK:0<K)(hδ:0<δ)
    (hcap:0<cap)(hcap1:cap≤1)(hLc:0<Lc)(hε:0<ε):
    ∃ρ τ C₁:ℝ,0<ρ∧0<τ∧0<C₁∧
      ∀i (hi:G.N ≤ i),Nonempty (ActualProductWedgePatches T i hi ρ τ C₁):=by
  obtain ⟨τ,b₀,C₁,hτ,hτ16,hb₀,hC₁,hLocal⟩:=T.actualSpatial_local_physical hn2 ha hC hK hδ hcap hcap1 hε
  obtain ⟨b₁,A,hb₁,hA,hLip⟩:=actualSpatial_family_physicalLip hn2 hK hδ ha hC hLc hε
  let ρ:=min (b₀/4) (b₁/4)
  have hρ:0<ρ:=lt_min (by positivity) (by positivity)
  refine ⟨ρ,τ,C₁,hρ,hτ,hC₁,?_⟩
  intro i hi
  let Q:=P.filtered hn
  let r:=T.F.r i
  let U:=fun j=>unitSphere n∩support (T.F.chi i j)
  have hCover(j:ℤ)(hj:j∈T.F.I i):∃I:Finset V,(I:Set V)⊆U j∧
      (I:Set V).PairwiseDisjoint (fun x=>ball x ((ρ*r j)/5))∧
      U j⊆⋃x∈I,ball x (ρ*r j)∧
      ∀y:V,((I.filter fun x=>y∈closedBall x (3*(ρ*r j))).card:ℝ)≤(21:ℝ)^(n+2):=
    projectorVariable_actual_equal_cover (show U j⊆unitSphere n from Set.inter_subset_left) (mul_pos hρ (T.F.scale i j hj).1)
  classical
  choose I hI hDisj hCov hOverlap using fun j:↥(T.F.I i)=>hCover j.val j.property
  let F(j:ℤ):Finset V:=if hj:j∈T.F.I i then I ⟨j,hj⟩ else ∅
  have hMem(j:ℤ)(hj:j∈T.F.I i)(x:V)(hx:x∈F j):x∈U j:=by
    apply hI ⟨j,hj⟩
    simpa only[F,dite_eq_left hj,Finset.mem_coe] using hx
  let Δ(j:ℤ)(x:V):ℝ:=(localNormalizedTrace (ENNReal.ofReal (Q.σ i)⁻¹•Q.area i) x (τ*Q.radius cap i x) univ).toReal
  have hLocal'(j:ℤ)(hj:j∈T.F.I i)(x:V)(hx:x∈F j):=
    hLocal i hi j hj x (hMem j hj x hx).1 (Or.inl (hMem j hj x hx).2)
  have hBig(j:ℤ)(hj:j∈T.F.I i)(x:V):
      closedBall x (3*ρ*r j)⊆ball x (b₀*r j):=by
    have hr:0<r j:=(T.F.scale i j hj).1
    have hρb:ρ≤b₀/4:=min_le_left _ _
    apply closedBall_subset_ball
    nlinarith [mul_le_mul_of_nonneg_right hρb hr.le,mul_pos hb₀ hr]
  have hBig₁(j:ℤ)(hj:j∈T.F.I i)(x:V):
      closedBall x (3*ρ*r j)⊆ball x (b₁*r j):=by
    have hr:0<r j:=(T.F.scale i j hj).1
    have hρb:ρ≤b₁/4:=min_le_right _ _
    apply closedBall_subset_ball
    nlinarith [mul_le_mul_of_nonneg_right hρb hr.le,mul_pos hb₁ hr]
  refine ⟨{
    centers := F
    density := Δ
    center_mem := hMem
    cover := ?_
    overlap_local := ?_
    wide_one := ?_
    density_eq := ?_
    density_range := ?_
    growth := ?_
    charge := ?_
    gradient := ?_ }⟩
  · intro j hj
    simpa only[F,dite_eq_left hj] using hCov ⟨j,hj⟩
  · intro j hj y
    have h:=hOverlap ⟨j,hj⟩ y
    have hEq:3*(ρ*r j)=3*ρ*r j:=by ring
    rw[hEq] at h
    exact_mod_cast (show (((F j).filter fun x=>y∈closedBall x (3*ρ*r j)).card:ℝ)≤(21:ℝ)^(n+2) from by
      simpa only[F,dite_eq_left hj] using h)
  · intro j hj x hx y hy
    exact (hLip hcap hcap1 P G T.F T.lower_Ddist T.upper_Ddist i hi j hj).2 x (hMem j hj x hx).1 (hMem j hj x hx).2 y
      ⟨hBig₁ j hj x hy.1,hy.2⟩
  · intro j hj x hx;rfl
  · intro j hj x hx
    obtain ⟨z,hz,hz0,hzb,_⟩:=hLocal' j hj x hx
    change z=Δ j x at hz
    exact hz ▸ ⟨hz0,hzb⟩
  · intro j hj x hx y hy h hh hsmall
    obtain ⟨z,hz,hz0,hzb,hGrowth,_⟩:=hLocal' j hj x hx
    change z=Δ j x at hz
    have hr:0<r j:=(T.F.scale i j hj).1
    have hρb:ρ≤b₀/4:=min_le_left _ _
    have hsmall':h≤b₀*r j:=by nlinarith [mul_le_mul_of_nonneg_right hρb hr.le]
    exact hz ▸ hGrowth y ⟨hBig j hj x hy.1,hy.2⟩ h hh hsmall'
  · intro j hj x hx y hy
    obtain ⟨z,hz,hz0,hzb,_,hCharge,_⟩:=hLocal' j hj x hx
    change z=Δ j x at hz
    exact hz ▸ hCharge y ⟨hBig j hj x hy.1,hy.2⟩
  · intro j hj x hx s y hy hball
    obtain ⟨z,hz,hz0,hzb,_,_,hGrad⟩:=hLocal' j hj x hx
    exact hGrad s y hy (hBig j hj x hball)

end YauGap.Hodge
