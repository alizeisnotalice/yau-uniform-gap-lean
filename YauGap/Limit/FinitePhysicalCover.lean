module

public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.Real
public import YauGap.Definitions

@[expose] public noncomputable section

open scoped ENNReal Topology BigOperators Classical
open Set Filter Metric MeasureTheory

namespace YauGap.Limit

/-- A positive uniform radius lower bound on a compact carrier makes any
disjoint family of real open balls finite. -/
theorem finite_disjoint_ball_centers {X:Type*}[MetricSpace X]
    {K U:Set X}(hK:IsCompact K)(hUK:U⊆K)(r:X→ℝ){ε:ℝ}(hε:0<ε)
    (hr:∀x∈U,ε≤r x)(hDisj:U.PairwiseDisjoint (fun x=>ball x (r x))):U.Finite:=by
  classical
  obtain ⟨I,hI⟩:=hK.elim_finite_subcover (fun x:X=>ball x (ε/3)) (fun _=>isOpen_ball)
    (fun x hx=>mem_iUnion.mpr ⟨x,mem_ball_self (by linarith)⟩)
  have hChoice (x:U):∃y:I,x.val∈ball y.val (ε/3):=by
    obtain ⟨y,hy⟩:=mem_iUnion.mp (hI (hUK x.property))
    obtain ⟨hyI,hxy⟩:=mem_iUnion.mp hy
    exact ⟨⟨y,hyI⟩,hxy⟩
  choose f hf using hChoice
  have hInj:Function.Injective f:=by
    intro x y hxy
    apply Subtype.ext
    by_contra hne
    have hx:=hf x
    have hy:=hf y
    rw[←hxy] at hy
    have hxyDist:dist x.val y.val<ε:=by
      have H:=dist_triangle x.val (f x).val y.val
      rw[dist_comm (f x).val y.val] at H
      linarith [mem_ball.mp hx,mem_ball.mp hy]
    have hPos:0<r x.val:=hε.trans_le (hr _ x.property)
    have hX:x.val∈ball x.val (r x.val):=mem_ball_self hPos
    have hY:x.val∈ball y.val (r y.val):=mem_ball.mpr (hxyDist.trans_le (hr _ y.property))
    exact (Set.disjoint_left.mp (hDisj x.property y.property hne) hX hY)
  letI:Finite U:=Finite.of_injective f hInj
  exact Set.toFinite U

/-- Genuine Vitali selection from a compact carrier, with no measurability
assumption on the retained centers, yielding the actual fivefold cover. -/
theorem exists_finite_disjoint_fivefold_cover {X:Type*}[MetricSpace X]
    {K U:Set X}(hK:IsCompact K)(hUK:U⊆K)(r:X→ℝ){ε R:ℝ}(hε:0<ε)
    (hr:∀x∈U,ε≤r x∧r x≤R):
    ∃s:Finset X,(s:Set X)⊆U ∧ (s:Set X).PairwiseDisjoint (fun x=>ball x (r x)) ∧
      U⊆⋃x∈s,ball x (5*r x):=by
  classical
  obtain ⟨V,hVU,hDisj,hCover⟩:=Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    U id r R (fun x hx=>(hr x hx).2) 5 (by norm_num)
  have hfin:=finite_disjoint_ball_centers hK (hVU.trans hUK) r hε
    (fun x hx=>(hr x (hVU hx)).1) hDisj
  let s:=hfin.toFinset
  have hs:(s:Set X)=V:=hfin.coe_toFinset
  refine ⟨s,hs.symm ▸ hVU,hs.symm ▸ hDisj,?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩:=hCover x hx
  have hyS:y∈s:=by rwa[←hs] at hy
  exact mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨hyS,hxy (mem_ball_self (hε.trans_le (hr x hx).1))⟩⟩

/-- Exact ambient Euclidean volume of a ball, expressed using the actual
positive volume of its unit ball. -/
theorem physicalVolume_ball_real {d:ℕ}(x:E d){r:ℝ}(hr:0<r):
    (volume:Measure (E d)).real (ball x r)=r^d*(volume:Measure (E d)).real (ball 0 1):=by
  unfold Measure.real
  rw[Measure.addHaar_ball_of_pos volume x hr,finrank_euclideanSpace,Fintype.card_fin,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)]

/-- For disjoint original ambient balls, comparability of their radii at
an intersection of twentyfold enlargements bounds the number of those
enlargements meeting a point. This is a real Euclidean volume packing
argument, with the constant deliberately nonsharp. -/
theorem physical_twentyfold_overlap {d:ℕ}(s:Finset (E d))(r:E d→ℝ)
    (hr:∀x∈s,0<r x)(hDisj:(s:Set (E d)).PairwiseDisjoint (fun x=>ball x (r x)))
    {K:ℝ}(hK:1≤K)(y:E d)
    (hCompare:∀x∈s,∀z∈s,y∈ball x (20*r x) → y∈ball z (20*r z) → r x ≤ K*r z):
    ((s.filter (fun x=> y∈ball x (20*r x))).card:ℝ)≤(21*K^2)^d:=by
  classical
  let F:=s.filter (fun x=>y∈ball x (20*r x))
  by_cases hEmpty:F=∅
  · change (F.card:ℝ)≤_
    rw[hEmpty,Finset.card_empty,Nat.cast_zero]
    positivity
  obtain ⟨x₀,hx₀⟩:=Finset.nonempty_iff_ne_empty.mpr hEmpty
  have hxS': x₀∈s:=(Finset.mem_filter.mp hx₀).1
  have hxY':y∈ball x₀ (20*r x₀):=(Finset.mem_filter.mp hx₀).2
  let t:=r x₀/K
  let R:=21*K*r x₀
  have hKpos:0<K:=zero_lt_one.trans_le hK
  have ht:0<t:=div_pos (hr _ hxS') hKpos
  have hR:0<R:=mul_pos (mul_pos (by norm_num) hKpos) (hr _ hxS')
  have hEach (x:E d)(hx:x∈F):t≤r x∧r x≤K*r x₀:=by
    obtain ⟨hxS,hxY⟩:=Finset.mem_filter.mp hx
    refine ⟨(div_le_iff₀ hKpos).2 ?_,hCompare x hxS x₀ hxS' hxY hxY'⟩
    · rw[mul_comm];exact hCompare x₀ hxS' x hxS hxY' hxY
  have hSmallDisj:(F:Set (E d)).PairwiseDisjoint (fun x=>ball x t):=by
    intro x hx z hz hne
    exact (hDisj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hz).1 hne).mono
      (ball_subset_ball (hEach x hx).1) (ball_subset_ball (hEach z hz).1)
  have hSubset:(⋃x∈F,ball x t)⊆ball y R:=by
    intro v hv
    obtain ⟨x,hx⟩:=mem_iUnion.mp hv
    obtain ⟨hxF,hvx⟩:=mem_iUnion.mp hx
    have hxy:=mem_ball.mp (Finset.mem_filter.mp hxF).2
    have hvx':dist v x<t:=hvx
    have hDist:=dist_triangle v x y
    rw[dist_comm x y] at hDist
    change dist v y<R
    have hT:r x₀/K≤K*r x₀:=by
      apply (div_le_iff₀ hKpos).2
      have hh:1≤K^2:=one_le_pow₀ hK
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (hr _ hxS').le]
    have hU:dist y x<20*(K*r x₀):=hxy.trans_le (mul_le_mul_of_nonneg_left (hEach x hxF).2 (by norm_num))
    change t≤_ at hT
    dsimp[R]
    linarith
  let V:ℝ:=(volume:Measure (E d)).real (ball 0 1)
  have hV:0<V:=ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' (measure_ball_lt_top).ne
  have hMass := measureReal_mono (μ:=(volume:Measure (E d))) hSubset (measure_ball_lt_top).ne
  rw[measureReal_biUnion_finset hSmallDisj (fun _ _=>measurableSet_ball)
    (fun _ _=>measure_ball_lt_top.ne)] at hMass
  simp_rw[physicalVolume_ball_real _ ht] at hMass
  rw[physicalVolume_ball_real _ hR] at hMass
  change (∑ x∈F,t^d*V)≤R^d*V at hMass
  rw[Finset.sum_const,nsmul_eq_mul] at hMass
  have hA:(F.card:ℝ)*t^d≤R^d:=
    (mul_le_mul_iff_left₀ hV).1 (by simpa only[mul_assoc] using hMass)
  have hRatio:R=(21*K^2)*t:=by dsimp[R,t];field_simp[hKpos.ne'] <;> ring
  rw[hRatio,mul_pow] at hA
  exact (mul_le_mul_iff_left₀ (pow_pos ht _)).1 hA

end YauGap.Limit
