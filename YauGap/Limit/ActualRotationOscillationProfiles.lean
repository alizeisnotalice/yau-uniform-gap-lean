module
public import YauGap.Limit.ActualRotationOscillationMass

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators NNReal
open MeasureTheory Set Filter Metric Function Finset
namespace YauGap.Limit

/-- An actual finite smooth nonnegative square partition on the
prescribed compact band, with every profile occupying a value interval
of length at most η. The common denominator is globally positive by
the additional smooth background (1-gate)². This preserves exact
sum of squares one on the band and at most one on all of ℝ. -/
theorem exists_actual_short_value_profiles {a b η:ℝ}(hab:a≤b)(hη:0<η):
    ∃(J:Finset ℝ)(φ:ℝ→ℝ→ℝ),
      (∀j∈J,ContDiff ℝ ∞ (φ j)∧HasCompactSupport (φ j)∧∀x,0≤φ j x)∧
      (∀x,∑j∈J,φ j x^2≤1)∧
      (∀x∈Icc a b,∑j∈J,φ j x^2=1)∧
      (∀j∈J,∀u v,φ j u≠0→φ j v≠0→|u-v|≤η):=by
  classical
  let c:=(a+b)/2
  let gate:ContDiffBump c:=⟨(b-a)/2+1,(b-a)/2+2,by linarith,by linarith⟩
  let K:=closedBall c gate.rOut
  obtain ⟨J,hCover⟩:=(isCompact_closedBall c gate.rOut).elim_finite_subcover
    (fun j:ℝ=>ball j (η/8)) (fun _=>isOpen_ball)
    (fun x hx=>mem_iUnion.mpr ⟨x,mem_ball_self (by positivity)⟩)
  let β (j:ℝ):ContDiffBump j:=⟨η/8,η/4,by positivity,by linarith⟩
  let W(x:ℝ):ℝ:=∑j∈J,β j x^2
  let D(x:ℝ):ℝ:=W x+(1-gate x)^2
  have hW0 (x:ℝ):0≤W x:=sum_nonneg fun _ _=>sq_nonneg _
  have hD (x:ℝ):0<D x:=by
    by_cases h:gate x=1
    · have hx:x∈K:=by
        apply mem_closedBall.mpr
        by_contra! hh
        have hz:=gate.zero_of_le_dist hh.le
        linarith
      obtain ⟨j,hj⟩:=mem_iUnion.mp (hCover hx)
      obtain ⟨hjJ,hjx⟩:=mem_iUnion.mp hj
      have he:β j x=1:=(β j).one_of_mem_closedBall (ball_subset_closedBall hjx)
      have hSum:β j x^2≤W x:=by
        change β j x^2≤∑j∈J,β j x^2
        exact single_le_sum (fun j _=>sq_nonneg (β j x)) hjJ
      rw[he] at hSum
      unfold D
      nlinarith[sq_nonneg (1-gate x)]
    · have hSq:0<(1-gate x)^2:=sq_pos_of_ne_zero (by intro he;apply h;linarith)
      exact add_pos_of_nonneg_of_pos (hW0 x) hSq
  have hWs:ContDiff ℝ ∞ W:=ContDiff.sum fun j _=>(β j).contDiff.pow 2
  have hDs:ContDiff ℝ ∞ D:=hWs.add ((contDiff_const.sub gate.contDiff).pow 2)
  have hRoot:ContDiff ℝ ∞ (fun x=>Real.sqrt (D x)):=hDs.sqrt (fun x=>(hD x).ne')
  let φ (j x:ℝ):ℝ:=β j x/Real.sqrt (D x)
  have hSum (x:ℝ):∑j∈J,φ j x^2=W x/D x:=by
    simp only[φ,div_pow,Real.sq_sqrt (hD x).le,←sum_div]
    rfl
  refine ⟨J,φ,?_,?_,?_,?_⟩
  · intro j hj
    refine ⟨(β j).contDiff.div hRoot (fun x=>(Real.sqrt_pos_of_pos (hD x)).ne'),?_,
      fun x=>div_nonneg (β j).nonneg (Real.sqrt_nonneg _)⟩
    have hSub:support (φ j)⊆support (β j:ℝ→ℝ):=by
      intro x hx
      apply mem_support.mpr
      intro he
      exact (mem_support.mp hx) (by unfold φ;rw[he,zero_div])
    exact (β j).hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _) (closure_mono hSub)
  · intro x
    rw[hSum]
    apply (div_le_one (hD x)).2
    exact le_add_of_nonneg_right (sq_nonneg _)
  · intro x hx
    have hg:gate x=1:=by
      apply gate.one_of_mem_closedBall
      rw[mem_closedBall,Real.dist_eq]
      change |x-(a+b)/2|≤(b-a)/2+1
      exact abs_le.mpr ⟨by linarith[hx.1],by linarith[hx.2]⟩
    have hEq:D x=W x:=by unfold D;rw[hg,sub_self,zero_pow (by norm_num : (2:ℕ)≠0),add_zero]
    rw[hSum,←hEq,div_self (hD x).ne']
  · intro j hj u v hu hv
    have hu':β j u≠0:=by
      intro he
      exact hu (by unfold φ;rw[he,zero_div])
    have hv':β j v≠0:=by
      intro he
      exact hv (by unfold φ;rw[he,zero_div])
    have hbu:u∈ball j (η/4):=by
      have he:u∈support (β j:ℝ→ℝ):=hu'
      rw[(β j).support_eq] at he
      exact he
    have hbv:v∈ball j (η/4):=by
      have he:v∈support (β j:ℝ→ℝ):=hv'
      rw[(β j).support_eq] at he
      exact he
    rw[←Real.dist_eq]
    have h:=dist_triangle u j v
    rw[dist_comm j v] at h
    linarith[mem_ball.mp hbu,mem_ball.mp hbv]

/-- A strict mismatch of length η makes every common profile product
zero. Consequently if the first value is in the partition band, the
squared profile-vector difference is at least one. -/
theorem actual_profile_difference_lower {ι:Type*}(J:Finset ι)(φ:ι→ℝ→ℝ)
    {η u v:ℝ}(hSum:∑j∈J,φ j u^2=1)
    (hWidth:∀j∈J,φ j u≠0→φ j v≠0→|u-v|≤η)(hMis:η < |u-v|):
    1≤∑j∈J,(φ j u-φ j v)^2:=by
  have hZero:∀j∈J,φ j u*φ j v=0:=by
    intro j hj
    by_cases h:φ j u=0
    · rw[h,zero_mul]
    · have hv:φ j v=0:=by
        by_contra! h'
        exact (not_le_of_gt hMis) (hWidth j hj h h')
      rw[hv,mul_zero]
  calc
    1=∑j∈J,φ j u^2:=hSum.symm
    _≤∑j∈J,(φ j u-φ j v)^2:=sum_le_sum fun j hj=>by
      nlinarith[hZero j hj,sq_nonneg (φ j v)]

end YauGap.Limit
