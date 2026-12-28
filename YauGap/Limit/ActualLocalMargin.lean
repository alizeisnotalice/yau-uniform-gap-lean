module
public import YauGap.Limit.SelectedCenterRegion
public import YauGap.Limit.ActualLocalFilterBounds

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators NNReal
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:Set (E (n+2))}{c:Round n→Bool}
    {hM:Hypersurface M}{hc:GlobalSides (wall M) c}

/-- Uniform physical chord increment from actual one-sided bounds on
the open chambers, with the true shared continuous trace across M. -/
theorem ActualChamberExtension.value_increment_scaled {a:E (n+2)→ℝ}{ha:ContDiff ℝ ∞ a}
    (A:ActualChamberExtension hM hc a ha){x:E (n+2)}(hx:x∈unitSphere n)
    {d r L:ℝ}(hd:0<d)(hr:0<r)(hr1:r≤1)(hL:0≤L)
    (hGrad:∀s y,y∈region M c s→y∈ball x r→d*‖roundGradient (A.chambers s) y‖≤L)
    {y:E (n+2)}(hy:y∈ball x r∩unitSphere n):
    |A.value y-A.value x|≤2*L/d*dist x y:=by
  let K:ℝ≥0:=(L/d).toNNReal
  have hK:(K:ℝ)=L/d:=Real.coe_toNNReal _ (div_nonneg hL hd.le)
  have hLip:=A.lipschitzOn_cap_of_open_gradient hx hr hr1 K
    (fun s y hs hyr=>by rw[hK];apply (le_div_iff₀ hd).2; simpa only[mul_comm] using hGrad s y hs hyr)
  have he:=hLip.dist_le_mul y hy x (show x∈ball x r∩unitSphere n from ⟨mem_ball_self hr,hx⟩)
  rw[Real.dist_eq,dist_comm y x,NNReal.coe_mul,NNReal.coe_ofNat,hK] at he
  exact he.trans_eq (by ring)

/-- At every actual sphere center in the wider region V≥1/4,
the same physical local gradient excludes any positive sublevel
competitor on a uniform smaller multiple of the density radius.
This works also at rotated points and at capped radii. -/
theorem uniform_sublevel_local_exclusion {ρ L:ℝ}(hρ:0<ρ)(hρ1:ρ≤1)(hL:0≤L):
    ∃ r:ℝ,0<r∧r≤ρ∧
      ∀{n:ℕ}{M:Set (E (n+2))}{c:Round n→Bool}
      {hM:Hypersurface M}{hc:GlobalSides (wall M) c}
      {a:E (n+2)→ℝ}{ha:ContDiff ℝ ∞ a}(A:ActualChamberExtension hM hc a ha)
      {x:E (n+2)}(hx:x∈unitSphere n){d:ℝ}(hd:0<d)(hd1:d≤1)
      (hV:1/4≤A.value x)
      (hGrad:∀s y,y∈region M c s→y∈ball x (ρ*d)→d*‖roundGradient (A.chambers s) y‖≤L),
      ∀y∈M,dist x y<r*d→1/8≤a y:=by
  let r:=min ρ ((16*(L+1))⁻¹)
  have hR:0<r:=lt_min hρ (by positivity)
  have hr:2*L*r≤1/8:=by
    have h:=mul_le_mul_of_nonneg_left (min_le_right ρ ((16*(L+1))⁻¹)) (show 0≤2*L by positivity)
    apply h.trans
    rw[←div_eq_mul_inv]
    apply (div_le_iff₀ (show 0<16*(L+1) by positivity)).2
    nlinarith
  refine ⟨r,hR,min_le_left _ _,?_⟩
  intro n M c hM hc a ha A x hx d hd hd1 hV hGrad y hy hyd
  have hb:y∈ball x (ρ*d):=by
    apply mem_ball.mpr
    rw[dist_comm]
    exact hyd.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hd.le)
  have hcap:y∈ball x (ρ*d)∩unitSphere n:=⟨hb,hM.2.2.1 y hy⟩
  have hInc:=A.value_increment_scaled hx hd (mul_pos hρ hd) (by nlinarith[mul_le_mul_of_nonneg_right hρ1 hd.le]) hL hGrad hcap
  have hInc':|A.value y-A.value x|≤1/8:=by
    refine hInc.trans ?_
    have hsmall:=mul_le_mul_of_nonneg_left hyd.le (show 0≤2*L/d by positivity)
    have hEq:2*L/d*(r*d)=2*L*r:=by field_simp[hd.ne']
    exact hsmall.trans (hEq.le.trans hr)
  rw[A.eqOn_value hy] at hInc'
  linarith[(abs_le.mp hInc').1]

end YauGap.Limit
