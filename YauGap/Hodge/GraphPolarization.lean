module

public import YauGap.Hodge.PenaltyBudget

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Filter Function Set
open YauGap.Resolvent YauGap.Normal

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (E (n+2))}

private theorem quadratic_cs {a b c : ℝ} (ha : 0≤a) (hc : 0≤c)
    (h : ∀ t : ℝ, 0≤a+2*t*b+t^2*c) : b^2≤a*c := by
  by_cases hp : 0<c
  · have hh := h (-b/c)
    have he : a+2*(-b/c)*b+(-b/c)^2*c=(a*c-b^2)/c := by field_simp; ring
    rw [he] at hh
    exact sub_nonneg.mp ((div_nonneg_iff.mp hh).resolve_right (fun hh => hp.not_ge hh.2) |>.1)
  · have hc₀ : c=0 := le_antisymm (le_of_not_gt hp) hc
    by_cases hb : b=0
    · simp [hb,hc₀]
    · have hh := h (-(a+1)/(2*b))
      rw [hc₀,mul_zero,add_zero] at hh
      have he : a+2*(-(a+1)/(2*b))*b = -1 := by field_simp; ring
      rw [he] at hh
      linarith

theorem graphThreshold_centered_nonneg (hM : Hypersurface M) (hn : 0<n)
    (T : graphClosure hM) (hT : T.val.fst ∈ centered hM) :
    0≤graphThreshold M T.val T.val := by
  obtain ⟨A,hA⟩ := exists_centered_test_approx hM T hT
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_graphThreshold hA hA)
    (Eventually.of_forall fun i => ?_)
  change 0≤graphThreshold M (A i).val (A i).val
  rw [graphThreshold_of_test hM]
  exact B_nonneg hM hn (A i)

theorem graphThreshold_comm (p q : PairL2 M) : graphThreshold M p q=graphThreshold M q p := by
  unfold graphThreshold
  rw [real_inner_comm p.snd,real_inner_comm p.fst]

theorem graphThreshold_add_right (p q r : PairL2 M) :
    graphThreshold M p (q+r)=graphThreshold M p q+graphThreshold M p r := by
  change ⟪p.snd,q.snd+r.snd⟫_ℝ-(n:ℝ)/2*⟪p.fst,q.fst+r.fst⟫_ℝ=_
  unfold graphThreshold
  rw [inner_add_right,inner_add_right]
  ring

theorem graphThreshold_add_left (p q r : PairL2 M) :
    graphThreshold M (p+q) r=graphThreshold M p r+graphThreshold M q r := by
  rw [graphThreshold_comm (p+q) r,graphThreshold_add_right,graphThreshold_comm r p,graphThreshold_comm r q]

theorem graphThreshold_smul_right (t : ℝ) (p q : PairL2 M) :
    graphThreshold M p (t • q)=t*graphThreshold M p q := by
  change ⟪p.snd,t • q.snd⟫_ℝ-(n:ℝ)/2*⟪p.fst,t • q.fst⟫_ℝ=_
  unfold graphThreshold
  rw [real_inner_smul_right,real_inner_smul_right]
  ring

theorem graphThreshold_smul_left (t : ℝ) (p q : PairL2 M) :
    graphThreshold M (t • p) q=t*graphThreshold M p q := by
  rw [graphThreshold_comm (t • p) q,graphThreshold_smul_right,graphThreshold_comm q p]

/-- Semidefinite form CS on the actual centered closed graph. -/
theorem graphThreshold_centered_sq_le (hM : Hypersurface M) (hn : 0<n)
    (u v : graphClosure hM) (hu : u.val.fst ∈ centered hM) (hv : v.val.fst ∈ centered hM) :
    (graphThreshold M u.val v.val)^2≤graphThreshold M u.val u.val*graphThreshold M v.val v.val := by
  refine quadratic_cs (graphThreshold_centered_nonneg hM hn u hu)
    (graphThreshold_centered_nonneg hM hn v hv) (fun t => ?_)
  have h := graphThreshold_centered_nonneg hM hn (u+t • v)
    (show u.val.fst+t • v.val.fst ∈ centered hM from (centered hM).add_mem hu ((centered hM).smul_mem t hv))
  change 0≤graphThreshold M (u.val+t • v.val) (u.val+t • v.val) at h
  rw [graphThreshold_add_left,graphThreshold_add_right,graphThreshold_add_right,
    graphThreshold_smul_left,graphThreshold_smul_left,graphThreshold_smul_right,
    graphThreshold_smul_right,graphThreshold_comm v.val u.val] at h
  linarith only [h]

/-- Polarization of the actual nonnegative Reilly cross energy on the whole
closed graph, including all mixed centered/un-centered test traces. -/
theorem graph_normal_cross_polarized_sq_le (hM : Hypersurface M) (hn : 0<n)
    {s : ℝ} (hs : 0<s) (x y : graphClosure hM) :
    let P := graphFullP hM hn hs
    let R := graphFullR hM hn hs
    (graphThreshold M (P x).val (R y).val+graphThreshold M (P y).val (R x).val)^2 ≤
      4*graphThreshold M (P x).val (R x).val*graphThreshold M (P y).val (R y).val := by
  let P := graphFullP hM hn hs
  let R := graphFullR hM hn hs
  let a := graphThreshold M (P x).val (R x).val
  let b := graphThreshold M (P x).val (R y).val+graphThreshold M (P y).val (R x).val
  let c := graphThreshold M (P y).val (R y).val
  have ha : 0≤a := (graphFullR_centered_cross hM hn hs x).2.2
  have hc : 0≤c := (graphFullR_centered_cross hM hn hs y).2.2
  have hh : (b/2)^2≤a*c := by
    refine quadratic_cs ha hc (fun t => ?_)
    have h := (graphFullR_centered_cross hM hn hs (x+t • y)).2.2
    change 0≤graphThreshold M (P (x+t • y)).val (R (x+t • y)).val at h
    rw [map_add,map_add,map_smul,map_smul] at h
    change 0≤graphThreshold M ((P x).val+t • (P y).val) ((R x).val+t • (R y).val) at h
    rw [graphThreshold_add_left,graphThreshold_add_right,graphThreshold_add_right,
      graphThreshold_smul_left,graphThreshold_smul_left,graphThreshold_smul_right,
      graphThreshold_smul_right] at h
    dsimp [a,b,c]
    linarith only [h]
  change b^2≤4*a*c
  linarith only [hh]

end YauGap.Hodge
