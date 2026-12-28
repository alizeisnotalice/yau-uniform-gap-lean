module

public import YauGap.Rotation.ProjectorVariableActualPatchCover

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- At each actual equal-radius cover, arbitrary fixed enlargements retain
bounded overlap, using true ambient Euclidean ball volumes. -/
theorem projectorVariable_equal_cover_overlap (I:Finset V) {r:ℝ} (hr:0<r)
    (hDisj:(I:Set V).PairwiseDisjoint (fun x=>ball x (r/5))) {L:ℝ} (hL:0≤L) (q:V):
    ((I.filter fun x=>q∈closedBall x (L*r)).card:ℝ)≤(5*(L+1))^(n+2):=by
  let J:=I.filter fun x=>q∈closedBall x (L*r)
  have hJ:(J:Set V).PairwiseDisjoint (fun x=>ball x (r/5)):=by
    intro x hx y hy hne
    exact hDisj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hne
  have hSub:(⋃x∈J,ball x (r/5))⊆ball q ((L+1)*r):=by
    intro y hy
    obtain ⟨x,hx⟩:=mem_iUnion.mp hy
    obtain ⟨hxJ,hyx⟩:=mem_iUnion.mp hx
    have hxq:=mem_closedBall.mp (Finset.mem_filter.mp hxJ).2
    have hd:=dist_triangle y x q
    rw [dist_comm x q] at hd
    exact mem_ball.mpr (by nlinarith only [hd,mem_ball.mp hyx,hxq,hr])
  let v:ℝ:=(volume:Measure V).real (ball 0 1)
  have hv:0<v:=ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hMass:=measureReal_mono (μ:=(volume:Measure V)) hSub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hJ (fun _ _=>measurableSet_ball) (fun _ _=>measure_ball_lt_top.ne)] at hMass
  simp_rw [physicalVolume_ball_real _ (by positivity : 0<r/5)] at hMass
  rw [physicalVolume_ball_real _ (by positivity : 0<(L+1)*r)] at hMass
  change (∑ _x∈J,(r/5)^(n+2)*v)≤((L+1)*r)^(n+2)*v at hMass
  rw [Finset.sum_const,nsmul_eq_mul] at hMass
  have hA:(J.card:ℝ)*(r/5)^(n+2)≤((L+1)*r)^(n+2):=
    (mul_le_mul_iff_left₀ hv).mp (by simpa only [mul_assoc] using hMass)
  rw [show (L+1)*r=5*(L+1)*(r/5) from by ring,mul_pow] at hA
  exact (mul_le_mul_iff_left₀ (pow_pos (by positivity : 0<r/5) _)).mp hA

end YauGap.Rotation
