module

public import YauGap.Limit.FinitePhysicalCover
public import YauGap.Harmonic.SpherePoincare
public import YauGap.Rotation.ProjectorVariableActualPartition

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Actual finite small balls at one fixed scale, with quantitative overlap
on the whole ambient space, including closed doubled and enlarged balls. -/
theorem projectorVariable_actual_equal_cover {U:Set V} (hU:U⊆unitSphere n)
    {r:ℝ} (hr:0<r):
    ∃ I:Finset V,(I:Set V)⊆U ∧
      (I:Set V).PairwiseDisjoint (fun x=>ball x (r/5)) ∧
      U⊆⋃ x∈I,ball x r ∧
      ∀q:V,((I.filter fun x=>q∈closedBall x (3*r)).card:ℝ)≤(21:ℝ)^(n+2) := by
  obtain ⟨I,hI,hDisj,hCover⟩:=exists_finite_disjoint_fivefold_cover (isCompact_unitSphere n) hU
    (fun _=>r/5) (by positivity : 0<r/5) (fun _ _=>⟨le_rfl,le_rfl⟩)
  refine ⟨I,hI,hDisj,?_,?_⟩
  · have he:5*(r/5)=r:=by ring
    simpa only [he] using hCover
  · intro q
    have hCount:=physical_twentyfold_overlap I (fun _=>r/5) (fun _ _=>by positivity)
      hDisj (K:=1) le_rfl q (fun _ _ _ _ _ _=>by simp)
    have hSub : I.filter (fun x=>q∈closedBall x (3*r))⊆I.filter (fun x=>q∈ball x (20*(r/5))) := by
      intro x hx
      obtain ⟨hxI,hxq⟩:=Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxI,mem_ball.mpr ((mem_closedBall.mp hxq).trans_lt (by linarith))⟩
    exact (by exact_mod_cast Finset.card_le_card hSub : ((I.filter fun x=>q∈closedBall x (3*r)).card:ℝ)≤
      ((I.filter fun x=>q∈ball x (20*(r/5))).card:ℝ)).trans (by simpa using hCount)

def projectorVariablePatchUnitBump (n:ℕ) : ContDiffBump (0:LocalAmbient n):=⟨1,2,by norm_num,by norm_num⟩

def projectorVariablePatchBump (x:V) (r:ℝ) (q:V):ℝ:=projectorVariablePatchUnitBump n (r⁻¹•(q-x))

theorem projectorVariable_patchBump_smooth (x:V) (r:ℝ) : ContDiff ℝ ∞ (projectorVariablePatchBump x r):=
  (projectorVariablePatchUnitBump n).contDiff.comp ((contDiff_const (c:=r⁻¹)).smul ((contDiff_id : ContDiff ℝ ∞ (id:V→V)).sub (contDiff_const (c:=x))) : ContDiff ℝ ∞ (fun q:V=>r⁻¹•(q-x)))

/-- The actual translated and rescaled bumps provide both required
derivative bounds by genuine affine-chain differentiation. -/
theorem projectorVariable_patchBump_bounds (n:ℕ) :
    ∃K≥0,∀ x:LocalAmbient n,∀r>0,
      (∀q,projectorVariablePatchBump x r q∈Icc (0:ℝ) 1) ∧
      (∀q∈closedBall x r,projectorVariablePatchBump x r q=1) ∧
      tsupport (projectorVariablePatchBump x r)⊆closedBall x (2*r) ∧
      ∀q,‖fderiv ℝ (projectorVariablePatchBump x r) q‖≤K/r ∧
        ‖fderiv ℝ (fderiv ℝ (projectorVariablePatchBump x r)) q‖≤K/r^2 := by
  let b:LocalAmbient n → ℝ:=projectorVariablePatchUnitBump n
  have hb:ContDiff ℝ ∞ b:=(projectorVariablePatchUnitBump n).contDiff
  have hC:HasCompactSupport b:=(projectorVariablePatchUnitBump n).hasCompactSupport
  have hD:ContDiff ℝ ∞ (fderiv ℝ b):=hb.fderiv_right (by simp)
  obtain ⟨D₁,h₁⟩:=hD.continuous.bounded_above_of_compact_support (hC.fderiv (𝕜:=ℝ))
  obtain ⟨D₂,h₂⟩:=(hD.continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((hC.fderiv (𝕜:=ℝ)).fderiv (𝕜:=ℝ))
  let K:=max 0 (max D₁ D₂)
  refine ⟨K,le_max_left _ _,fun x r hr=>?_⟩
  let p:=projectorVariablePatchBump x r
  have hNorm q:‖r⁻¹•(q-x)‖=dist q x/r:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),dist_eq_norm,div_eq_mul_inv,mul_comm]
  have hOn (q:LocalAmbient n) (hq:q∈closedBall x r):p q=1:=by
    apply (projectorVariablePatchUnitBump n).one_of_mem_closedBall
    change dist (r⁻¹•(q-x)) 0≤1
    rw [dist_zero_right,hNorm]
    exact (div_le_one hr).mpr (mem_closedBall.mp hq)
  have hSupp:tsupport p⊆closedBall x (2*r):=by
    apply closure_minimal _ isClosed_closedBall
    intro q hq
    by_contra hOff
    have h0:p q=0:=by
      apply (projectorVariablePatchUnitBump n).zero_of_le_dist
      change 2≤dist (r⁻¹•(q-x)) 0
      rw [dist_zero_right,hNorm]
      exact (le_div_iff₀ hr).mpr (lt_of_not_ge hOff).le
    exact mem_support.mp hq h0
  have hFirst:fderiv ℝ p=fun q=>r⁻¹•fderiv ℝ b (r⁻¹•(q-x)):=by
    funext q
    change fderiv ℝ (fun z=>b (r⁻¹•(z-x))) q=_
    rw [fderiv_comp_sub (f:=fun y=>b (r⁻¹•y)) x,fderiv_comp_smul]
  refine ⟨fun q=>⟨(projectorVariablePatchUnitBump n).nonneg,(projectorVariablePatchUnitBump n).le_one⟩,hOn,hSupp,?_⟩
  intro q
  constructor
  · rw [show projectorVariablePatchBump x r=p from rfl,hFirst,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact (mul_le_mul_of_nonneg_left ((h₁ _).trans ((le_max_left _ _).trans (le_max_right _ _))) (inv_nonneg.mpr hr.le)).trans_eq (by ring)
  · rw [show projectorVariablePatchBump x r=p from rfl,hFirst]
    have hderiv : DifferentiableAt ℝ (fun q=>fderiv ℝ b (r⁻¹•(q-x))) q:=
      (hD.comp ((contDiff_const (c:=r⁻¹)).smul ((contDiff_id : ContDiff ℝ ∞ (id:LocalAmbient n→LocalAmbient n)).sub (contDiff_const (c:=x))) : ContDiff ℝ ∞ (fun q:LocalAmbient n=>r⁻¹•(q-x)))).differentiable (by simp) q
    change ‖fderiv ℝ (r⁻¹ • (fun q=>fderiv ℝ b (r⁻¹•(q-x)))) q‖≤_
    rw [fderiv_const_smul hderiv,fderiv_comp_sub (f:=fun y=>fderiv ℝ b (r⁻¹•y)) x,fderiv_comp_smul]
    let A:=fderiv ℝ (fderiv ℝ b) (r⁻¹•(q-x))
    change ‖r⁻¹•(r⁻¹•A)‖≤_
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ((mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.opNorm_smul_le _ _) (norm_nonneg _)).trans ?_)
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((h₂ _).trans ((le_max_right _ _).trans (le_max_right _ _))) (inv_nonneg.mpr hr.le))
      (inv_nonneg.mpr hr.le)).trans_eq (by ring)

end YauGap.Rotation
