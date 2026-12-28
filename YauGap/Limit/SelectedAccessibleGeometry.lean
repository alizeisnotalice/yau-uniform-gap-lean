module
public import YauGap.Limit.ActualAccessibleBase

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators NNReal
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Contacts Normalization Spectral
  YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}

/-- The same selected actual center, global competitor, local wider
region and all base data consumed by the final rotation receiver.
The finitely many discarded initial indices have empty center sets.
The cap is chosen only after all absolute neighborhood constants. -/
structure SelectedAccessibleGeometry (P:SelectedPhysicalData M hM)(hn:0<n)
    (K Λ c₀ δm B δ₀ θ:ℝ)(L:ℝ≥0) where
  N : ℕ
  D : ∀i,N ≤ i →ActualSelectedCenter P hn K Λ c₀ δm B i
  H : ∀i,ActualSelectedPositiveH P hn i
  competitor : ∀i hi,(competitors ((P.filtered hn).M i) (D i hi).v).Nonempty
  base : ActualAccessibleBase (P.filtered hn) δ₀ θ L
  center_eq : ∀i hi,base.C i=(D i hi).region
  center_empty : ∀i < N,base.C i=∅
  retained_neighborhood : ∀i hi,∀x∈base.C i,
    ball x (40*θ*(P.filtered hn).radius δ₀ i x)∩unitSphere n⊆(D i hi).widerRegion (H i)
  localRadius : ℝ
  localRadius_pos : 0<localRadius
  localRadius_bound : localRadius≤1/16
  localValueBound : ℝ
  localValueBound_pos : 0<localValueBound
  localGradients : ∀i hi,∀x∈(D i hi).widerRegion (H i),
    let Q:=P.filtered hn
    let d:=Q.radius δ₀ i x
    ∀s y,y∈region (Q.M i) (Q.c i) s→y∈ball x (localRadius*d)→
      d*‖roundGradient ((Q.A i).chambers s) y‖≤(L:ℝ)∧
      d*‖roundGradient ((Q.B i).chambers s) y‖≤(L:ℝ)∧
      d*‖roundGradient ((H i).A.chambers s) y‖≤(L:ℝ)∧
      d*‖roundGradient ((D i hi).Z.chambers s) y‖≤(L:ℝ)
  localValues : ∀i hi,∀x∈(D i hi).widerRegion (H i),
    let Q:=P.filtered hn
    ∀y∈ball x (localRadius*Q.radius δ₀ i x)∩unitSphere n,
      |(Q.A i).value y|≤localValueBound∧|(Q.B i).value y|≤localValueBound∧
      (H i).A.value y≤localValueBound∧0≤(H i).A.value y∧
      0≤(D i hi).Z.value y∧(D i hi).Z.value y≤1
  densityFraction : ℝ
  densityFraction_pos : 0<densityFraction
  densityFraction_bound : densityFraction≤1/16
  compensatedConstant : ℝ
  compensated_pos : 0<compensatedConstant
  localCharge : ∀i hi,∀x∈(D i hi).widerRegion (H i),
    let Q:=P.filtered hn
    let d:=Q.radius δ₀ i x
    let ν:=ENNReal.ofReal (Q.σ i)⁻¹ • Q.area i
    let Δ:=(localNormalizedTrace ν x (densityFraction*d) univ).toReal
    ∀y∈ball x (localRadius*d)∩Q.M i,(D i hi).g y=1∧Δ*|(H i).charge.value y|≤compensatedConstant
  localGrowth : ∀i hi,∀x∈(D i hi).widerRegion (H i),
    let Q:=P.filtered hn
    let d:=Q.radius δ₀ i x
    let ν:=ENNReal.ofReal (Q.σ i)⁻¹ • Q.area i
    let Δ:=(localNormalizedTrace ν x (densityFraction*d) univ).toReal
    ∀y∈ball x (localRadius*d)∩unitSphere n,∀s:ℝ,0<s → s≤localRadius*d →
      (Q.area i).real (ball y s)≤compensatedConstant*Δ*(Q.σ i/d)*s^n

/-- Actual all-geometric accessible base from the exact selected data,
with absolute local constants first and then arbitrary sufficiently
small capped radius. This leaves only the true rotation bad-set
oscillation theorem, not any upstream physical estimate. -/
theorem exists_selected_accessible_geometry (P:SelectedPhysicalData M hM)(hn:2≤n):
    ∃K Λ c₀ δm B θ:ℝ,∃L:ℝ≥0,0<K∧1≤Λ∧0<c₀∧0<δm∧0≤B∧
      0<θ∧20*θ≤1/4∧40*θ*(L:ℝ)≤1/4∧
      ∀δ₀:ℝ,0<δ₀→δ₀≤1→Nonempty (SelectedAccessibleGeometry P
        (show 0<n by omega) K Λ c₀ δm B δ₀ θ L):=by
  classical
  let hn':0<n:=by omega
  let Q:=P.filtered hn'
  obtain ⟨K,Λ,c₀,δm,B,hK,hΛ,hc₀,hδm,hB,hData⟩:=exists_selected_center_region_actual P hn'
  obtain ⟨τ,ρ,L₁,R,C,hτ,hτ16,hρ,hρ16,hL₁,hR,hC,hLocal⟩:=uniform_selected_region_local_allcaps hn hK
  obtain ⟨r,hr,hrρ,hMargin⟩:=uniform_selected_retained_margin hK hδm hρ (by linarith) hL₁.le
  let L:ℝ≥0:=L₁.toNNReal
  have hL:(L:ℝ)=L₁:=Real.coe_toNNReal _ hL₁.le
  let θ:=min (r/40) ((160*(L₁+1))⁻¹)
  have hθ:0<θ:=lt_min (by positivity) (by positivity)
  have hθr:40*θ≤r:=by
    have h:=min_le_left (r/40) ((160*(L₁+1))⁻¹)
    nlinarith[h]
  have hθsmall:20*θ≤1/4:=by linarith[hrρ,hρ16,hθr]
  have hθL:40*θ*(L:ℝ)≤1/4:=by
    rw[hL]
    have ht:θ≤(160*(L₁+1))⁻¹:=min_le_right _ _
    have hm:=mul_le_mul_of_nonneg_left ht (show 0≤40*L₁ by positivity)
    calc
      _=40*L₁*θ:=by ring
      _≤40*L₁*(160*(L₁+1))⁻¹:=hm
      _≤_:=by rw[←div_eq_mul_inv];apply (div_le_iff₀ (by positivity : 0<160*(L₁+1))).2;linarith
  refine ⟨K,Λ,c₀,δm,B,θ,L,hK,hΛ,hc₀,hδm,hB,hθ,hθsmall,hθL,?_⟩
  intro δ₀ hδ₀ hδ₁
  have hComp:=eventually_selected_center_competitors P hn hc₀ hδm hδ₀ hδ₁ (K:=K) (Λ:=Λ) (B:=B)
  obtain ⟨N,hN⟩:=eventually_atTop.mp (hData.and hComp)
  let D (i:ℕ)(hi:N ≤ i):ActualSelectedCenter P hn' K Λ c₀ δm B i:=Classical.choice (hN i hi).1
  let H i:=selectedResolvedH P hn' i
  let S(i:ℕ):Set (E (n+2)):=if hi:N ≤ i then (D i hi).region else ∅
  have hSeq (i:ℕ)(hi:N ≤ i):S i=(D i hi).region:=dif_pos hi
  have hEmpty (i:ℕ)(hi:i < N):S i=∅:=dif_neg (not_le.mpr hi)
  have hSub (i:ℕ):S i⊆unitSphere n:=by
    intro x hx
    by_cases hi:N ≤ i
    · rw[hSeq i hi] at hx
      exact (Q.hM i).2.2.1 x ((D i hi).region_subset_surface hx)
    · have h:=hEmpty i (lt_of_not_ge hi);rw[h] at hx;exact False.elim hx
  have hCenterBand (i:ℕ)(x:E (n+2))(hx:x∈S i):(Q.B i).value x∈Icc (3/4:ℝ) (9/4):=by
    by_cases hi:N ≤ i
    · rw[hSeq i hi] at hx
      exact ((D i hi).region_margin hx).1
    · rw[hEmpty i (lt_of_not_ge hi)] at hx;exact False.elim hx
  have hwider (i:ℕ)(hi:N ≤ i)(x:E (n+2))(hx:x∈S i):x∈(D i hi).widerRegion (H i):=by
    rw[hSeq i hi] at hx
    have hMrg:=(D i hi).region_margin hx
    have hHx:(H i).A.value x≤K:=by
      have hM: x∈Q.M i:=(D i hi).region_subset_surface hx
      rw[(H i).A.eqOn_value hM,(H i).trace_eq hM]
      exact hMrg.2.1
    exact ⟨(Q.hM i).2.2.1 x ((D i hi).region_subset_surface hx),by linarith[hMrg.1.1],
      by linarith[hMrg.1.2],by linarith,by linarith[hMrg.2.2]⟩
  have hGrad (i:ℕ)(hi:N ≤ i)(x:E (n+2))(hx:x∈(D i hi).widerRegion (H i)):=
    (hLocal hδ₀ hδ₁ P (D i hi) (H i) x hx).1
  have hVal (i:ℕ)(hi:N ≤ i)(x:E (n+2))(hx:x∈(D i hi).widerRegion (H i)):=
    (hLocal hδ₀ hδ₁ P (D i hi) (H i) x hx).2.1
  have hMass:∀ᶠ i in atTop,c₀/2≤(Q.area i).real (S i):=by
    filter_upwards[eventually_ge_atTop N] with i hi
    rw[hSeq i hi];exact (D i hi).retained_mass
  have hRsub (i:ℕ)(x:E (n+2))(hx:x∈S i):ball x (20*θ*Q.radius δ₀ i x)⊆ball x (ρ*Q.radius δ₀ i x):=by
    obtain ⟨a,ha,hD⟩:=physicalDensityRadius_positive (Q.hM i) hn' (Q.κ i) (Q.hσ i) hδ₀ hδ₁
    apply ball_subset_ball
    exact mul_le_mul_of_nonneg_right (by linarith[hrρ,hθr]) (ha.trans_le (hD x (hSub i hx)).1).le
  have hA:∀ᶠ i in atTop,∀x∈S i,∀s y,y∈region (Q.M i) (Q.c i) s→
    y∈ball x (20*θ*Q.radius δ₀ i x)→‖roundGradient ((Q.A i).chambers s) y‖≤(L/(Q.radius δ₀ i x).toNNReal:ℝ≥0):=by
    filter_upwards[eventually_ge_atTop N] with i hi
    intro x hx s y hy hyr
    obtain ⟨a,ha,hD⟩:=physicalDensityRadius_positive (Q.hM i) hn' (Q.κ i) (Q.hσ i) hδ₀ hδ₁
    have hd:0<Q.radius δ₀ i x:=ha.trans_le (hD x (hSub i hx)).1
    rw[NNReal.coe_div,hL,Real.coe_toNNReal _ hd.le]
    apply (le_div_iff₀ hd).2
    rw[mul_comm]
    exact (hGrad i hi x (hwider i hi x hx) s y hy (hRsub i x hx hyr)).1
  have hBgrad:∀ᶠ i in atTop,∀x∈S i,∀s y,y∈region (Q.M i) (Q.c i) s→
    y∈ball x (20*θ*Q.radius δ₀ i x)→‖roundGradient ((Q.B i).chambers s) y‖≤(L/(Q.radius δ₀ i x).toNNReal:ℝ≥0):=by
    filter_upwards[eventually_ge_atTop N] with i hi
    intro x hx s y hy hyr
    obtain ⟨a,ha,hD⟩:=physicalDensityRadius_positive (Q.hM i) hn' (Q.κ i) (Q.hσ i) hδ₀ hδ₁
    have hd:0<Q.radius δ₀ i x:=ha.trans_le (hD x (hSub i hx)).1
    rw[NNReal.coe_div,hL,Real.coe_toNNReal _ hd.le]
    apply (le_div_iff₀ hd).2
    rw[mul_comm]
    exact (hGrad i hi x (hwider i hi x hx) s y hy (hRsub i x hx hyr)).2.1
  have hValues:∀ᶠ i in atTop,∀x∈S i,∀y∈ball x (20*θ*Q.radius δ₀ i x)∩unitSphere n,
      ‖(Q.A i).value y‖≤R:=by
    filter_upwards[eventually_ge_atTop N] with i hi
    intro x hx y hy
    rw[Real.norm_eq_abs]
    exact (hVal i hi x (hwider i hi x hx) y ⟨hRsub i x hx hy.1,hy.2⟩).1
  obtain ⟨W₁,hW₁,hBulk⟩:=selectedV_bulk_band_bound P hn'
  obtain ⟨W₂,hW₂,hTrace⟩:=selectedF_intrinsic_bands P hn'
  obtain ⟨W₃,hW₃,hTail⟩:=selectedFilter_tail P hn' (n+8) (n+8) (n+8) (1/4) (by norm_num)
  let W:=max W₁ (max W₂ W₃)
  have hSmeas (i:ℕ):MeasurableSet (S i):=by
    by_cases hi:N ≤ i
    · rw[hSeq i hi]
      exact (D i hi).region_measurable
    · rw[hEmpty i (lt_of_not_ge hi)]
      exact MeasurableSet.empty
  let E:ActualAccessibleBase Q δ₀ θ L:={
    C:=S
    Cmeas:=hSmeas
    subsetSphere:=hSub
    q:=c₀/2
    qpos:=half_pos hc₀
    centerMass:=hMass
    centerBand:=hCenterBand
    σzero:=P.sigma_zero
    gradA:=hA
    gradB:=hBgrad
    R:=R
    valuesA:=hValues
    W:=W
    W_nonneg:=hW₁.trans (le_max_left _ _)
    bulkBand:=Eventually.of_forall fun i=>(hBulk i).trans (le_max_left _ _)
    traceBand:=Eventually.of_forall fun i=>(hTrace i).2.trans ((le_max_left _ _).trans (le_max_right _ _))
    tail:=Eventually.of_forall fun i=>(hTail i).trans ((le_max_right _ _).trans (le_max_right _ _))
    reilly_zero:=filteredPhysicalSequence_reilly_zero hn' (fun i=>M (P.k i)) (fun i=>hM (P.k i)) P.u
      P.κ P.σ P.hκ P.hσ P.defect_zero
  }
  refine ⟨{
    N:=N
    D:=D
    H:=H
    competitor:=fun i hi=>(hN i hi).2 (D i hi)
    base:=E
    center_eq:=hSeq
    center_empty:=hEmpty
    retained_neighborhood:=?_
    localRadius:=ρ
    localRadius_pos:=hρ
    localRadius_bound:=hρ16
    localValueBound:=R
    localValueBound_pos:=hR
    localGradients:=?_
    localValues:=hVal
    densityFraction:=τ
    densityFraction_pos:=hτ
    densityFraction_bound:=hτ16
    compensatedConstant:=C
    compensated_pos:=hC
    localCharge:=?_
    localGrowth:=?_
  }⟩
  · intro i hi x hx
    have hx':x∈(D i hi).region:=(hSeq i hi) ▸ hx
    obtain ⟨a,ha,hD⟩:=physicalDensityRadius_positive (Q.hM i) hn' (Q.κ i) (Q.hσ i) hδ₀ hδ₁
    have hd:0<Q.radius δ₀ i x:=ha.trans_le (hD x (hSub i hx)).1
    have hd1:Q.radius δ₀ i x≤1:=(hD x (hSub i hx)).2.trans hδ₁
    have hG:=hGrad i hi x (hwider i hi x hx)
    have hS:ball x (40*θ*Q.radius δ₀ i x)∩unitSphere n⊆ball x (r*Q.radius δ₀ i x)∩unitSphere n:=
      fun y hy=>⟨ball_subset_ball (mul_le_mul_of_nonneg_right hθr hd.le) hy.1,hy.2⟩
    exact hS.trans (hMargin (D i hi) (H i) x hx' hd hd1 (fun s y hy hyr=>(hG s y hy hyr).2.1)
          (fun s y hy hyr=>(hG s y hy hyr).2.2.1) (fun s y hy hyr=>(hG s y hy hyr).2.2.2))
  · intro i hi x hx
    rw[hL]
    exact hGrad i hi x hx
  · intro i hi x hx
    exact (hLocal hδ₀ hδ₁ P (D i hi) (H i) x hx).2.2.1
  · intro i hi x hx
    exact (hLocal hδ₀ hδ₁ P (D i hi) (H i) x hx).2.2.2

end YauGap.Limit
