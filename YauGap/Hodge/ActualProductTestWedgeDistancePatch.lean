module
public import YauGap.Hodge.ActualProductTestWedgeAlphaFields
public import YauGap.Rotation.ProjectedGradientDistanceFinite
public import YauGap.Sampling.ActualSpatialCutoffPhysicalLip

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit YauGap.Normalization
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators NNReal
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs}{hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ}{L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}(T:ActualSpatialContactFamily G a C Lc ε)

/-- A genuinely uniform neighborhood of either actual cutoff support
lies in the strict positive-distance contact region. This is stronger
than mere positivity of the contact at the center. -/
theorem actualProduct_distance_patch (hn2:2≤n)(ha:0<a)(hC:0<C)(hK:0<K)(hδ:0<δ)
    (hcap:0<cap)(hcap1:cap≤1)(hLc:0<Lc)(hε:0<ε):
    ∃b>0,∀i (hi:G.N ≤ i),∀j∈T.F.I i,∀x∈unitSphere n,
      T.F.chi i j x≠0∨T.F.Aroot i j x≠0 →
      ∀y∈ball x (b*T.F.r i j)∩unitSphere n,
        y∈T.R i hi ∧ T.F.r i j/16<T.F.Ddist i y:=by
  obtain ⟨ρ,S,hρ,hS,hScore⟩:=actualSpatial_selectedScore_lip hn2 hK hδ
  let b:=min (ρ/(4*C)) (min (1/(64*C*S)) (1/(16*Real.exp Lc)))
  have hb:0<b:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨b,hb,?_⟩
  intro i hi j hj x hx hnz y hy
  let Q:=P.filtered hn
  let D:=G.D i hi
  let r:=T.F.r i j
  let d:=Q.radius cap i x
  have hr:0<r:=(T.F.scale i j hj).1
  obtain ⟨hWide,hd,hdc,hdε,hrd,hdr⟩:=T.actualSpatial_active_radius ha hC hK hδ hcap hε i hi j hj x hx hnz
  have hNear:b*r≤ρ*d:=by
    have hh:b*(4*C)≤ρ:=(le_div_iff₀ (by positivity)).mp (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_left hrd hb.le).trans (by nlinarith [mul_le_mul_of_nonneg_right hh hd.le])
  have hSx:∀k,actualSpatialScores K δ ((Q.B i).value x) ((G.H i).A.value x) (D.Z.value x) k<3/4:=by
    intro k
    rcases hnz with h|h
    · unfold ActualSpatialCutoffFamily.chi at h
      rw[dite_eq_left hi] at h
      exact ((actualSpatialChi_margin h).1 k).trans (by norm_num)
    · unfold ActualSpatialCutoffFamily.Aroot at h
      rw[dite_eq_left hi] at h
      exact (actualSpatialAroot_margin h).1 k
  have hScore' := hScore hcap hcap1 P D (G.H i) x hWide y ⟨ball_subset_ball hNear hy.1,hy.2⟩
  have hDb:dist y x<b*r:=mem_ball.mp hy.1
  have hratio:dist y x/d≤4*C*b:=by
    apply (div_le_iff₀ hd).mpr
    exact hDb.le.trans ((mul_le_mul_of_nonneg_left hrd hb.le).trans_eq (by ring))
  have hB:b*(64*C*S)≤1:=(le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hDiff:S/d*dist y x≤1/16:=by
    calc
      _=S*(dist y x/d):=by ring
      _≤S*(4*C*b):=mul_le_mul_of_nonneg_left hratio hS.le
      _≤_:=by nlinarith
  have hWy:y∈D.widerRegion (G.H i):=by
    refine ⟨hy.2,(actualSpatialScores_outer hK hδ).mp ?_⟩
    intro k
    have hh:=(abs_le.mp ((hScore' k).trans hDiff)).2
    linarith [hSx k]
  have hLip:|T.F.Ddist i y-T.F.Ddist i x|≤Real.exp Lc*dist y x:=by
    simp only[ActualSpatialCutoffFamily.Ddist,dite_eq_left hi]
    exact Contacts.distance_lipschitz (Q.hM i).1 D.continuous_v (G.competitor i hi) hLc.le y x
  have hbe:b*(16*Real.exp Lc)≤1:=(le_div_iff₀ (by positivity)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  have hLip':|T.F.Ddist i y-T.F.Ddist i x|≤r/16:=hLip.trans (by
    calc
      _≤Real.exp Lc*(b*r):=mul_le_mul_of_nonneg_left hDb.le (Real.exp_nonneg _)
      _≤_:=by nlinarith [mul_le_mul_of_nonneg_right hbe hr.le])
  have hDd:= (T.F.actualSpatial_family_weight_one ha hcap hε hK hδ i hi x hx j hj hnz).2.2
  have hlow:r/16<T.F.Ddist i y:=by linarith [(abs_le.mp hLip').1,hDd.1]
  have hrU:r≤T.F.upper i:=by
    unfold ActualSpatialCutoffFamily.I at hj
    rw[ite_eq_left hi] at hj
    exact actualSpatialScaleList_upper (by linarith [T.F.lower_pos i,T.F.lower_le i]) hj
  have hhi:T.F.Ddist i y<a*min cap ε:=by
    linarith [(abs_le.mp hLip').2,hDd.2,T.F.upper_small i]
  refine ⟨?_,hlow⟩
  have he:y∈T.R i hi∩unitSphere n:=by
    rw[T.trace_R]
    exact ⟨hWy,show 0<T.F.Ddist i y∧T.F.Ddist i y<a*min cap ε from ⟨by linarith,hhi⟩⟩
  exact he.1

end YauGap.Hodge
