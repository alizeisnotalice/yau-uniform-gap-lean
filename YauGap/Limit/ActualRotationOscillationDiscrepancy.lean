module
public import YauGap.Limit.ActualRotationOscillationHaar

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators NNReal
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Contacts Normalization Rotation Hodge
  YauGap.Normal YauGap.Frequency
open MeasureTheory.Measure

/-- A true local oscillation forces discrepancy from any fixed trace
value on an entire small relative sphere ball. The fraction c₁ is
chosen independently of the discrepancy threshold ε. The ball radius
fraction can depend on ε, but not on the surface, point, r or b. -/
theorem actual_oscillation_discrepancy_ball {K ρ L:ℝ}
    (hK:1≤K)(hρ:0<ρ)(hL:0≤L):
    ∃c₁ b₀:ℝ,0<c₁ ∧ 0<b₀ ∧ ∀ε:ℝ,0<ε →
      ∃α:ℝ,0<α ∧ α≤1/8 ∧
      ∀{n:ℕ}(w:E (n+2)→ℝ)(y:RoundSphere n)(F:ℝ)
        {d r b:ℝ},0 < d → 0 < r → d ≤ K*r → r ≤ K*d → 0 < b → b ≤ b₀ →
      (∀u∈ball y.val (ρ*d)∩unitSphere n,∀v∈ball y.val (ρ*d)∩unitSphere n,
        |w u-w v|≤(2*L/d)*dist u v)→
      (∃u∈unitSphere n,∃v∈unitSphere n,
        u∈ball y.val (c₁*b*d)∧v∈ball y.val (c₁*b*d)∧ε*b<w u-w v)→
      ∃ z:RoundSphere n,dist y.val z.val≤b*r/8∧
        projectedGradientBall z (α*b*r)⊆ {v:RoundSphere n | ε*b/4 < |w v.val-F| } := by
  have hK0:0<K:=zero_lt_one.trans_le hK
  let c₁:ℝ:=(16*K)⁻¹
  let b₀:=min 1 (ρ/K)
  have hc₁:0<c₁:=by unfold c₁;positivity
  have hb₀:0<b₀:=lt_min zero_lt_one (div_pos hρ hK0)
  refine ⟨c₁,b₀,hc₁,hb₀,?_⟩
  intro ε hε
  let α:=min (1/8:ℝ) (ε/(16*(L+1)*K))
  have hα:0<α:=lt_min (by norm_num) (by positivity)
  have hα8:α≤1/8:=min_le_left _ _
  refine ⟨α,hα,hα8,?_⟩
  intro n w y F d r b hd hr hdKr hrKd hb hbSmall hLip hOsc
  have ht:0<b*r:=mul_pos hb hr
  have hρd:b*r≤ρ*d:=by
    have hm: b*K≤ρ:=(le_div_iff₀ hK0).mp (hbSmall.trans (min_le_right _ _))
    calc
      _≤b*(K*d):=mul_le_mul_of_nonneg_left hrKd hb.le
      _=(b*K)*d:=by ring
      _≤ρ*d:=mul_le_mul_of_nonneg_right hm hd.le
  have hsmall:c₁*b*d≤b*r/16:=by
    calc
      _≤c₁*b*(K*r):=mul_le_mul_of_nonneg_left hdKr (by positivity)
      _=b*r/16:=by unfold c₁;field_simp
  obtain ⟨u,hu,v,hv,huB,hvB,hDiff⟩:=hOsc
  have hOne:∃z∈unitSphere n,dist y.val z<b*r/16∧ε*b/2< |w z-F| :=by
    by_cases h:ε*b/2< |w u-F|
    · refine ⟨u,hu,?_,h⟩
      rw[dist_comm]
      exact (mem_ball.mp huB).trans_le hsmall
    · have hV:ε*b/2< |w v-F| :=by
        by_contra! hV
        linarith[(abs_le.mp (le_of_not_gt h)).2,(abs_le.mp hV).1]
      refine ⟨v,hv,?_,hV⟩
      rw[dist_comm]
      exact (mem_ball.mp hvB).trans_le hsmall
  obtain ⟨q,hq,hqB,hqDiff⟩:=hOne
  let z:RoundSphere n:=⟨q,mem_sphere_zero_iff_norm.mpr hq⟩
  refine ⟨z,by change dist y.val q≤b*r/8;linarith,?_⟩
  intro a ha
  have haS:a.val∈unitSphere n:=mem_sphere_zero_iff_norm.mp a.property
  have haGeo:sphericalRotationDistance z a<α*b*r:=ha
  have haCh:dist a.val q≤sphericalRotationDistance z a:=by
    change dist a z≤sphericalRotationDistance z a
    exact root_wedge_chord_le_angle a z
  have hqIn:q∈ball y.val (ρ*d)∩unitSphere n:=by
    refine ⟨mem_ball.mpr ?_,hq⟩
    rw[dist_comm]
    linarith
  have haIn:a.val∈ball y.val (ρ*d)∩unitSphere n:=by
    refine ⟨mem_ball.mpr ?_,haS⟩
    have htD:=dist_triangle a.val q y.val
    rw[dist_comm q y.val] at htD
    have hαt:=mul_le_mul_of_nonneg_right hα8 ht.le
    nlinarith
  have hInc:=hLip q hqIn a.val haIn
  rw[dist_comm q a.val] at hInc
  have hInc':|w q-w a.val|≤ε*b/8:=by
    apply hInc.trans
    have hqv:dist a.val q≤α*b*r:=haCh.trans haGeo.le
    have hmul:=mul_le_mul_of_nonneg_left hqv (show 0≤2*L/d by positivity)
    have hαe:α*(16*(L+1)*K)≤ε:=
      (le_div_iff₀ (by positivity : 0<16*(L+1)*K)).mp (min_le_right _ _)
    have hLα:2*L*α*K≤ε/8:=by
      nlinarith [show 0≤α*K by positivity]
    have hratio:r/d≤K:=(div_le_iff₀ hd).mpr hrKd
    calc
      _≤(2*L/d)*(α*b*r):=hmul
      _=(2*L*α*b)*(r/d):=by ring
      _≤(2*L*α*b)*K:=mul_le_mul_of_nonneg_left hratio (by positivity)
      _=(2*L*α*K)*b:=by ring
      _≤ε*b/8:=by linarith[mul_le_mul_of_nonneg_right hLα hb.le]
  have hTri:|w q-F|≤|w q-w a.val|+|w a.val-F| :=abs_sub_le _ _ _
  change ε*b/4< |w a.val-F|
  linarith [mul_pos hε hb]

end YauGap.Limit
