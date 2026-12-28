module
public import YauGap.Rotation.ProjectedGradientRegularPatchAngleBudget
public import YauGap.Hodge.ActualProductTestWedgePatchGeometry
public import YauGap.Rotation.IncrementAngularCutoffMass

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric Finset
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization YauGap.Sampling YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "Sph" => RoundSphere n
local notation "GR" => orthogonalStabilizer (0:V)
variable {Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs}{hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ}{L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}{T:ActualSpatialContactFamily G a C Lc ε}
variable {i:ℕ}{hi:G.N ≤ i}{ρ τ C₁:ℝ}(F:ActualProductWedgePatches T i hi ρ τ C₁)
set_option maxHeartbeats 2500000

theorem projectedRegular_selected_patch_rows (hρ:0<ρ)(hC₁:0≤C₁)(hLc:0<Lc)
    (j:ℤ)(hj:j∈T.F.I i)(x:V)(hx:x∈F.centers j):
    let Q:=P.filtered hn
    let r:=T.F.r i j
    let μ:=surfaceMeasure (Q.M i)
    let U:=closedBall x (3*ρ*r)
    let S:=actualProductWedgePatchSource T ρ i j x
    let κ:=F.density j x*(2^n*C₁*Q.σ i/Q.κ i/r)
    ∀q s,0<s→s≤ρ*r→
      (μ.restrict U) (ball q s)≤ENNReal.ofReal (κ*s^n)∧
      (μ.restrict S) (ball q s)≤ENNReal.ofReal (κ*s^n):=by
  dsimp only
  intro q s hs hsr
  let Q:=P.filtered hn
  let r:=T.F.r i j
  let μ:=surfaceMeasure (Q.M i)
  let U:=closedBall x (3*ρ*r)
  let U':=U∩Q.M i
  let S:=actualProductWedgePatchSource T ρ i j x
  let κ:=F.density j x*(2^n*C₁*Q.σ i/Q.κ i/r)
  haveI:IsFiniteMeasure μ:=surfaceMeasure_finite (Q.hM i).1 (Q.hM i).2.2.2.1
  haveI:IsFiniteMeasure (Q.area i):=Q.area_finite i
  have hκ:0<Q.κ i:=P.hκ i
  have hσ:0<Q.σ i:=P.hσ i
  have hr:0<r:=(T.F.scale i j hj).1
  have hΔ:0≤F.density j x:=(F.density_range j hj x hx).1
  have hRestr:μ.restrict U=μ.restrict U':=by
    apply Measure.restrict_congr_set
    filter_upwards [ae_restrict_mem (μ:=μHE[n]) (Q.hM i).1.measurableSet] with z hz
    simp [U',hz]
  have hGrow:∀y∈U',μ (ball y (2*s))≤ENNReal.ofReal (κ*s^n):=by
    intro y hy
    have hg:=(F.growth j hj x hx y ⟨hy.1,(Q.hM i).2.2.1 y hy.2⟩ (2*s)
      (by positivity) (by linarith [hsr,mul_pos hρ hr])).2
    have hG:Q.area i (ball y (2*s))≤ENNReal.ofReal (C₁*F.density j x*(Q.σ i/r)*(2*s)^n):=
      (measure_mono ball_subset_closedBall).trans (by
        have he:=ENNReal.ofReal_le_ofReal hg
        rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at he)
    unfold PhysicalNormalSequence.area at hG
    rw [Measure.smul_apply,smul_eq_mul] at hG
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hκ).ne' ENNReal.ofReal_ne_top).mp
    refine hG.trans_eq ?_
    rw [←ENNReal.ofReal_mul hκ.le]
    congr 1
    dsimp [κ]
    rw [mul_pow]
    field_simp [hκ.ne',hr.ne'] <;> ring
  refine ⟨?_,?_⟩
  · change (μ.restrict U) (ball q s)≤_
    rw [hRestr]
    exact root_wedge_restricted_ball_growth μ U' (measurableSet_closedBall.inter (Q.hM i).1.measurableSet) s _ hGrow q
  · exact actualProduct_wedge_patch_row F hρ hC₁ hLc j hj x hx q s hs hsr

/-- Actual pair allocations for the finite patch centers at each
fixed dyadic scale. The sharp bound is used before summing over local
patches, and every local allocation is for the same physical Borel
normal angle and same centers as the compensated normal wedge. -/
theorem projectedRegular_selected_patch_angle (a₀:Sph)(w:V)(hw:‖w‖=1)(haw:⟪a₀.val,w⟫_ℝ=0)
    (μ:Measure GR)[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    (ν:Measure (orthogonalStabilizer (a₀:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    (hn2:2≤n)(hρ:0<ρ)(hLc:0<Lc):
    ∃b₀ C₀:ℝ,0<b₀∧0<C₀∧
    ∀ (i:ℕ) (hi : G.N ≤ i) (F:ActualProductWedgePatches T i hi ρ τ C₁),∀j∈T.F.I i,∀ {t b B_j:ℝ},0<t→t≤b₀*T.F.r i j→48*t≤b*T.F.r i j→0≤B_j→
      let Q:=P.filtered hn
      (∀s,0<s→s≤b*T.F.r i j→(ENNReal.ofReal (Q.κ i)*roundVolume n univ)^2*
        ENNReal.ofReal (angularScaleSharpIntegral μ ν w s (sphericalSurfaceMeasure (Q.M i))
          (fun y:Sph=>T.F.A i j y.val) (physicalSurfaceNormal (Q.M i) (Q.c i)))≤ENNReal.ofReal B_j)→
      ∃J:V→ℝ,(∀x∈F.centers j,0≤J x∧
        projectedRegular_weightedPair ((surfaceMeasure (Q.M i)).restrict (closedBall x (3*ρ*T.F.r i j)))
          ((surfaceMeasure (Q.M i)).restrict (actualProductWedgePatchSource T ρ i j x)) n
          (projectedRegularBorelAngle (Q.M i) (Q.c i)) (10*t)≤ENNReal.ofReal (J x)∧
        projectedRegular_normalPair ((surfaceMeasure (Q.M i)).restrict (closedBall x (3*ρ*T.F.r i j)))
          ((surfaceMeasure (Q.M i)).restrict (actualProductWedgePatchSource T ρ i j x)) n
          (projectedRegularBorelAngle (Q.M i) (Q.c i)) (12*t)≤ENNReal.ofReal (J x))∧
        ∑x∈F.centers j,J x≤C₀*B_j/(Q.κ i)^2:=by
  obtain ⟨δA,CA,hδA,hCA,hEst⟩:=projectedRegular_borel_normalpair_bound n hn2
  obtain ⟨δK,CK,hδK,hCK,hKernel⟩:=exists_actualCompactAngularKernel hn2 μ hw haw ν
  let b₀:=min (δA/96) (δK/96)
  refine ⟨b₀,4*(21:ℝ)^(n+2)*CA,lt_min (by positivity) (by positivity),by positivity,?_⟩
  intro i hi F j hj t b B_j ht htb hSharpR hB
  dsimp only
  intro hSharp
  let Q:=P.filtered hn
  let R:=T.F.r i j
  let U(x:V):Set V:=closedBall x (3*ρ*R)
  let S(x:V):Set V:=actualProductWedgePatchSource T ρ i j x
  let V₀:Set V:=⋃x∈F.centers j,U x
  let η:=surfaceMeasure (Q.M i)
  let angle:=projectedRegularBorelAngle (Q.M i) (Q.c i)
  haveI:IsFiniteMeasure η:=surfaceMeasure_finite (Q.hM i).1 (Q.hM i).2.2.2.1
  have hR:0<R:=(T.F.scale i j hj).1
  have hR1:R≤1:=(T.F.scale i j hj).2
  have hV₀:MeasurableSet V₀:=MeasurableSet.biUnion (F.centers j).countable_toSet (fun x hx=>measurableSet_closedBall)
  have hU(x:V)(hx:x∈F.centers j):U x⊆V₀:=fun y hy=>mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hx,hy⟩⟩
  have hS(x:V):MeasurableSet (S x):=((measurableSet_eq_fun (T.F.chi_measurable i j hLc) measurable_const).compl).inter measurableSet_closedBall
  have hIncl(x:V):S x⊆U x:=inter_subset_right.trans (closedBall_subset_closedBall (by nlinarith [mul_pos hρ hR]))
  have hCount(y:V):((F.centers j).filter (fun x=>y∈S x)).card≤21^(n+2):=
    (Finset.card_le_card (fun x hx=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,hIncl x (Finset.mem_filter.mp hx).2⟩)).trans
      (F.overlap_local j hj y)
  have hUnit(x:Sph)(hx:x.val∈V₀):T.F.A i j x.val=1:=by
    obtain ⟨y,hy⟩:=mem_iUnion.mp hx
    obtain ⟨hyF,hyx⟩:=mem_iUnion.mp hy
    exact F.wide_one j hj y hyF x.val ⟨hyx,mem_sphere_zero_iff_norm.mp x.property⟩
  have hA:Measurable (fun y:Sph=>T.F.A i j y.val):=
    ((T.F.Aroot_measurable_actual i j hLc).pow_const 2).comp measurable_subtypeVal
  have hA0(y:Sph):0≤T.F.A i j y.val∧T.F.A i j y.val≤1:=by
    unfold ActualSpatialCutoffFamily.A
    exact ⟨sq_nonneg _,by simpa using pow_le_pow_left₀ (T.F.Aroot_range i j y.val).1 (T.F.Aroot_range i j y.val).2 2⟩
  have hPair(s:ℝ)(hs:0<s)(hst:s≤12*t):
      projectedRegular_normalPair (η.restrict V₀) (η.restrict V₀) n angle s≤ENNReal.ofReal (CA*B_j/(Q.κ i)^2):=by
    have hbδA:b₀≤δA/96:=min_le_left _ _
    have hbδK:b₀≤δK/96:=min_le_right _ _
    have htb₀:t≤b₀:=htb.trans (mul_le_of_le_one_right (show 0≤b₀ from (lt_min (show 0<δA/96 by positivity) (show 0<δK/96 by positivity)).le) hR1)
    have hsδA:4*s<δA:=by linarith
    have hsδK:4*s<δK:=by linarith
    obtain ⟨Ker⟩:=hKernel (4*s) (by positivity) hsδK
    exact hEst (Q.hM i) (Q.hc i) hV₀ a₀ w hw haw (μ:=μ) (ν:=ν) _ hA hA0 hUnit
      (P.hκ i) hB hs hsδA Ker.sharp.ball_measurable (hSharp (4*s) (by positivity) (by linarith))
  obtain ⟨J,hJ,hSum⟩:=projectedRegular_patch_angle_budget (F.centers j) η S U V₀ hV₀
    (fun x _=>hS x) (fun x hx=>(hIncl x).trans (hU x hx)) hU (21^(n+2)) hCount n angle
    (projectedRegular_borelAngle_measurable (Q.hM i) (Q.hc i)) ht (show 0≤CA*B_j/(Q.κ i)^2 by positivity) hPair
  refine ⟨J,hJ,hSum.trans_eq ?_⟩
  push_cast
  ring

end YauGap.Rotation
