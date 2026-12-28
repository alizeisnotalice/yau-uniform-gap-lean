module
public import YauGap.Limit.SelectedWiderContactRegion

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators NNReal
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Contacts Normalization YauGap.Normal YauGap.Frequency

/-- Shrink just the physical neighborhood fraction, preserving the
identical center set, selected surface, normal pair, all energy
estimates and all actual scale parameters. -/
def ActualAccessibleBase.shrink {n:ℕ}{P:PhysicalNormalSequence n}{δ θ:ℝ}{L:ℝ≥0}
    (T:ActualAccessibleBase P δ θ L){θ':ℝ}(hδ:0≤δ)(hθ:θ'≤θ):
    ActualAccessibleBase P δ θ' L where
  C:=T.C
  Cmeas:=T.Cmeas
  subsetSphere:=T.subsetSphere
  q:=T.q
  qpos:=T.qpos
  centerMass:=T.centerMass
  centerBand:=T.centerBand
  σzero:=T.σzero
  gradA:=T.gradA.mono fun i hi x hx s y hy hyB=>hi x hx s y hy
    (ball_subset_ball (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ (by norm_num))
      (densityRadius_nonneg _ _ _ _ _ hδ)) hyB)
  gradB:=T.gradB.mono fun i hi x hx s y hy hyB=>hi x hx s y hy
    (ball_subset_ball (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ (by norm_num))
      (densityRadius_nonneg _ _ _ _ _ hδ)) hyB)
  R:=T.R
  valuesA:=T.valuesA.mono fun i hi x hx y hy=>hi x hx y
    ⟨ball_subset_ball (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ (by norm_num))
      (densityRadius_nonneg _ _ _ _ _ hδ)) hy.1,hy.2⟩
  W:=T.W
  W_nonneg:=T.W_nonneg
  bulkBand:=T.bulkBand
  traceBand:=T.traceBand
  tail:=T.tail
  reilly_zero:=T.reilly_zero

/-- Same actual geometry, no re-selection, with any smaller fixed
relative neighborhood. The four local gradient/value/charge/growth
bounds keep their original, unshrunk local radius. -/
def SelectedAccessibleGeometry.shrink {n:ℕ}{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}
    {P:SelectedPhysicalData M hM}{hn:0<n}{K Λ c₀ δm B δ₀ θ:ℝ}{L:ℝ≥0}
    (G:SelectedAccessibleGeometry P hn K Λ c₀ δm B δ₀ θ L){θ':ℝ}
    (hδ:0≤δ₀)(hθ:θ'≤θ):SelectedAccessibleGeometry P hn K Λ c₀ δm B δ₀ θ' L where
  N:=G.N
  D:=G.D
  H:=G.H
  competitor:=G.competitor
  base:=G.base.shrink hδ hθ
  center_eq:=G.center_eq
  center_empty:=G.center_empty
  retained_neighborhood:=fun i hi x hx y hy=>G.retained_neighborhood i hi x hx
    ⟨ball_subset_ball (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ (by norm_num))
      (densityRadius_nonneg _ _ _ _ _ hδ)) hy.1,hy.2⟩
  localRadius:=G.localRadius
  localRadius_pos:=G.localRadius_pos
  localRadius_bound:=G.localRadius_bound
  localValueBound:=G.localValueBound
  localValueBound_pos:=G.localValueBound_pos
  localGradients:=G.localGradients
  localValues:=G.localValues
  densityFraction:=G.densityFraction
  densityFraction_pos:=G.densityFraction_pos
  densityFraction_bound:=G.densityFraction_bound
  compensatedConstant:=G.compensatedConstant
  compensated_pos:=G.compensated_pos
  localCharge:=G.localCharge
  localGrowth:=G.localGrowth

/-- The fixed neighborhood fraction may be chosen as small as any
positive function of the already fixed finite constants, before choosing
the density cap and leaving all selected data unchanged. -/
theorem exists_selected_accessible_geometry_bounded_theta
    {n:ℕ}{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM)(hn:2≤n)
    (bnd:ℝ→ℝ→ℝ→ℝ→ℝ→ℝ≥0→ℝ)
    (hbnd:∀K Λ c₀ δm B L,0<K→1≤Λ→0<c₀→0<δm→0≤B→0<bnd K Λ c₀ δm B L):
    ∃K Λ c₀ δm B θ:ℝ,∃L:ℝ≥0,0<K∧1≤Λ∧0<c₀∧0<δm∧0≤B∧
      0<θ∧20*θ≤1/4∧40*θ*(L:ℝ)≤1/4∧θ≤bnd K Λ c₀ δm B L∧
      ∀δ₀:ℝ,0<δ₀→δ₀≤1→Nonempty (SelectedAccessibleGeometry P
        (show 0<n by omega) K Λ c₀ δm B δ₀ θ L):=by
  obtain ⟨K,Λ,c₀,δm,B,θ,L,hK,hΛ,hc₀,hδm,hB,hθ,hθsmall,hθL,hG⟩:=
    exists_selected_accessible_geometry P hn
  let θ':=min θ (bnd K Λ c₀ δm B L)
  have hpos:0<θ':=lt_min hθ (hbnd K Λ c₀ δm B L hK hΛ hc₀ hδm hB)
  have hle:θ'≤θ:=min_le_left _ _
  refine ⟨K,Λ,c₀,δm,B,θ',L,hK,hΛ,hc₀,hδm,hB,hpos,by linarith,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) L.coe_nonneg).trans hθL,
    min_le_right _ _,?_⟩
  intro δ₀ hδ₀ hδ₁
  obtain ⟨G⟩:=hG δ₀ hδ₀ hδ₁
  exact ⟨G.shrink hδ₀.le hle⟩

end YauGap.Limit
