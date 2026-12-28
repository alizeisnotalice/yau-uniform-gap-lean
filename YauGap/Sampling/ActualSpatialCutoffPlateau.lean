module

public import YauGap.Sampling.ActualSpatialCutoffSelectedGate
public import YauGap.Limit.SelectedAccessibleShrink

@[expose] public noncomputable section
open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic YauGap.Separation YauGap.Limit YauGap.Normalization
variable {n:ℕ}
set_option maxHeartbeats 1000000

def actualSpatialScoreLip (K δ:ℝ) : ℝ:=2+4/7+1/(3*K)+2/δ

def actualSpatialThetaBound (n:ℕ) (K δ:ℝ) (L:ℝ≥0) : ℝ :=
  1/(240*actualSpatialScoreLip K δ*((L:ℝ)+1)*physicalRadiusConstant n)

theorem actualSpatialThetaBound_pos (n:ℕ) {K δ:ℝ} (hK:0<K) (hδ:0<δ) (L:ℝ≥0) :
    0<actualSpatialThetaBound n K δ L := by
  have hR:0<physicalRadiusConstant n:=zero_lt_one.trans_le (physicalRadiusConstant_ge_one n)
  unfold actualSpatialThetaBound actualSpatialScoreLip
  positivity

theorem actualSpatialScore_change {K δ V H Z V' H' Z' A:ℝ}
    (hK:0<K) (hδ:0<δ) (hA:0≤A)
    (hV:|V'-V|≤A) (hH:|H'-H|≤A) (hZ:|Z'-Z|≤A):
    ∀ j,|actualSpatialScores K δ V' H' Z' j-actualSpatialScores K δ V H Z j|≤
      actualSpatialScoreLip K δ*A := by
  intro j
  have hLip : 0≤actualSpatialScoreLip K δ:=by unfold actualSpatialScoreLip;positivity
  fin_cases j
  · change |2*(3/4-V')-2*(3/4-V)|≤_
    rw [show 2*(3/4-V')-2*(3/4-V)=(-2)*(V'-V) by ring,abs_mul,abs_neg,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
    refine (mul_le_mul_of_nonneg_left hV (by norm_num)).trans ?_
    exact mul_le_mul_of_nonneg_right (by unfold actualSpatialScoreLip;linarith [show 0≤1/(3*K) by positivity,show 0≤2/δ by positivity]) hA
  · change |(4/7)*(V'-9/4)-(4/7)*(V-9/4)|≤_
    rw [show (4/7)*(V'-9/4)-(4/7)*(V-9/4)=(4/7)*(V'-V) by ring,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤4/7)]
    refine (mul_le_mul_of_nonneg_left hV (by norm_num)).trans ?_
    exact mul_le_mul_of_nonneg_right (by unfold actualSpatialScoreLip;linarith [show 0≤1/(3*K) by positivity,show 0≤2/δ by positivity]) hA
  · change |(H'/K-1)/3-(H/K-1)/3|≤_
    rw [show (H'/K-1)/3-(H/K-1)/3=(1/(3*K))*(H'-H) by ring,abs_mul,abs_of_nonneg (by positivity :0≤1/(3*K))]
    refine (mul_le_mul_of_nonneg_left hH (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (by unfold actualSpatialScoreLip;linarith [show 0≤2/δ by positivity]) hA
  · change |2*(Z'-(1-δ))/δ-2*(Z-(1-δ))/δ|≤_
    rw [show 2*(Z'-(1-δ))/δ-2*(Z-(1-δ))/δ=(2/δ)*(Z'-Z) by ring,abs_mul,abs_of_nonneg (by positivity :0≤2/δ)]
    refine (mul_le_mul_of_nonneg_left hZ (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (by unfold actualSpatialScoreLip;linarith [show 0≤1/(3*K) by positivity]) hA

/-- On actual selected 15θd neighborhoods the stricter plateau
conditions hold, not merely membership in the wider open region.
The local gradient estimates at each point of the neighborhood and
density-radius comparability give a common cap Lipschitz constant. -/
theorem actualSpatial_selectedPlateau {M:ℕ→Set (E (n+2))} {hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM) (hn:0<n) {K Λ c₀ δ B cap θ:ℝ} {L:ℝ≥0}
    (G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L)
    (hK:0<K) (hδ:0<δ) (hcap:0<cap) (hcap1:cap≤1) (hθ:0<θ)
    (hθs:20*θ≤1/4) (hθb:θ≤actualSpatialThetaBound n K δ L)
    (i:ℕ) (hi:G.N ≤ i) (x:E (n+2)) (hx:x∈G.base.C i) :
    let Q:=P.filtered hn
    ∀y∈ball x (15*θ*Q.radius cap i x)∩unitSphere n,
      ∀j,actualSpatialScores K δ ((Q.B i).value y) ((G.H i).A.value y) ((G.D i hi).Z.value y) j≤1/8 := by
  let Q:=P.filtered hn
  let d:=Q.radius cap i x
  let R₀:=15*θ*d
  let R:=physicalRadiusConstant n
  have hR:0<R:=zero_lt_one.trans_le (physicalRadiusConstant_ge_one n)
  have hxS:=G.base.subsetSphere i hx
  obtain ⟨m,hm,hRad⟩:=physicalDensityRadius_positive (Q.hM i) hn (Q.κ i) (Q.hσ i) hcap hcap1
  have hd:0<d:=hm.trans_le (hRad x hxS).1
  have hd1:d≤1:=(hRad x hxS).2.trans hcap1
  have hR₀:0<R₀:=by dsimp [R₀];positivity
  have hR₀1:R₀≤1:=by
    dsimp [R₀]
    have hθ':15*θ≤1:=by linarith
    exact (mul_le_of_le_one_left hd.le hθ').trans hd1
  have hSub : ball x R₀∩unitSphere n⊆(G.D i hi).widerRegion (G.H i):=by
    intro y hy
    exact G.retained_neighborhood i hi x hx
      ⟨ball_subset_ball (show R₀≤40*θ*d by dsimp [R₀];nlinarith [mul_nonneg hθ.le hd.le]) hy.1,hy.2⟩
  let A:ℝ≥0:=⟨(L:ℝ)*R/d,by positivity⟩
  have hGrad (s:Bool) (y:E (n+2)) (hy:y∈region (Q.M i) (Q.c i) s) (hyB:y∈ball x R₀) :
      ‖roundGradient ((Q.B i).chambers s) y‖≤(A:ℝ)∧
      ‖roundGradient ((G.H i).A.chambers s) y‖≤(A:ℝ)∧
      ‖roundGradient ((G.D i hi).Z.chambers s) y‖≤(A:ℝ):=by
    have hyS : y∈unitSphere n:=mem_sphere_zero_iff_norm.mp (region_subset _ _ _ hy).1
    have hyDist:dist y x≤d/4:=
      (mem_ball.mp hyB).le.trans (by dsimp [R₀];nlinarith [mul_nonneg hθ.le hd.le,mul_nonneg (show 0≤1/4-15*θ by linarith) hd.le])
    have hNear: d/R≤Q.radius cap i y:=
      (physicalDensityRadius_near (Q.hM i) hn (Q.κ i) (Q.hσ i) hcap hcap1 hxS hyS hyDist).1
    have hdy:0<Q.radius cap i y:=hm.trans_le (hRad y hyS).1
    have hG := G.localGradients i hi y (hSub ⟨hyB,hyS⟩) s y hy
      (mem_ball_self (mul_pos G.localRadius_pos hdy))
    have hb (a:ℝ) (ha:0≤a) (h:a*Q.radius cap i y≤(L:ℝ)) : a≤(A:ℝ):=by
      change a≤(L:ℝ)*R/d
      apply (le_div_iff₀ hd).2
      have hh: a*(d/R)≤(L:ℝ):=(mul_le_mul_of_nonneg_left hNear ha).trans h
      have hh':a*(d/R)*R≤(L:ℝ)*R:=mul_le_mul_of_nonneg_right hh hR.le
      rwa [show a*(d/R)*R=a*d by field_simp [hR.ne']] at hh'
    exact ⟨hb _ (norm_nonneg _) (by simpa only [mul_comm] using hG.2.1),
      hb _ (norm_nonneg _) (by simpa only [mul_comm] using hG.2.2.1),
      hb _ (norm_nonneg _) (by simpa only [mul_comm] using hG.2.2.2)⟩
  have hV:= (Q.B i).lipschitzOn_cap_of_open_gradient hxS hR₀ hR₀1 A (fun s y hy hyB=>(hGrad s y hy hyB).1)
  have hH:= (G.H i).A.lipschitzOn_cap_of_open_gradient hxS hR₀ hR₀1 A (fun s y hy hyB=>(hGrad s y hy hyB).2.1)
  have hZ:= (G.D i hi).Z.lipschitzOn_cap_of_open_gradient hxS hR₀ hR₀1 A (fun s y hy hyB=>(hGrad s y hy hyB).2.2)
  change ∀y∈ball x R₀∩unitSphere n,∀j,actualSpatialScores K δ ((Q.B i).value y) ((G.H i).A.value y) ((G.D i hi).Z.value y) j≤1/8
  intro y hy j
  have hxB : x∈ball x R₀∩unitSphere n:=⟨mem_ball_self hR₀,hxS⟩
  let U:ℝ:=30*θ*(L:ℝ)*R
  have hU:0≤U:=by dsimp [U];positivity
  have hLip (f:E (n+2)→ℝ) (hf:LipschitzOnWith (2*A) f (ball x R₀∩unitSphere n)) :
      |f y-f x|≤U:=by
    have hb:=hf.dist_le_mul y hy x hxB
    rw [Real.dist_eq,NNReal.coe_mul,NNReal.coe_ofNat] at hb
    refine hb.trans ?_
    change 2*((L:ℝ)*R/d)*dist y x≤_
    exact (mul_le_mul_of_nonneg_left (mem_ball.mp hy.1).le (by positivity)).trans_eq
      (by dsimp [R₀,U];field_simp [hd.ne'];ring)
  have hDiff:=actualSpatialScore_change hK hδ hU (hLip _ hV) (hLip _ hH) (hLip _ hZ) j
  have hxD : x∈(G.D i hi).region:=by rwa [G.center_eq i hi] at hx
  have hMrg:=(G.D i hi).region_margin hxD
  have hxH : (G.H i).A.value x≤K:=by
    have hxM: x∈Q.M i:=(G.D i hi).region_subset_surface hxD
    rw [(G.H i).A.eqOn_value hxM,(G.H i).trace_eq hxM]
    exact hMrg.2.1
  have hS0 := (actualSpatialScores_center hK hδ).mpr
    ⟨hMrg.1.1,hMrg.1.2,hxH,hMrg.2.2⟩ j
  have hU' : actualSpatialScoreLip K δ*U≤1/8:=by
    have hSL:0<actualSpatialScoreLip K δ:=by unfold actualSpatialScoreLip;positivity
    have hθ' : θ≤1/(240*actualSpatialScoreLip K δ*((L:ℝ)+1)*R):=hθb
    have hDen:0<240*actualSpatialScoreLip K δ*((L:ℝ)+1)*R:=by positivity
    have hdθ:θ*(240*actualSpatialScoreLip K δ*((L:ℝ)+1)*R)≤1:=(le_div_iff₀ hDen).mp hθ'
    have hpos:0≤θ*actualSpatialScoreLip K δ*R:=by positivity
    dsimp [U]
    nlinarith [hpos]
  linarith [(abs_le.mp hDiff).2,hS0,hU']

end YauGap.Sampling
