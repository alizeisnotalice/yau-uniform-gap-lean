module

public import YauGap.Rotation.ProjectorVariableActualPatchCover

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- A physical equal-radius finite Vitali cover, actual scaled bump, and
quantitative smooth subordinate partition on an arbitrary sphere patch.
The ambient overlap holds even off the sphere and applies to closed
triple balls (larger than the actual partition support). -/
theorem projectorVariable_actual_patch_partition (n:ℕ):
    ∃D≥0,∀ {U:Set (LocalAmbient n)},U⊆unitSphere n → ∀r>0,
      ∃(I:Finset (LocalAmbient n)) (χ:LocalAmbient n → LocalAmbient n → ℝ),
        (I:Set (LocalAmbient n))⊆U ∧
        (I:Set (LocalAmbient n)).PairwiseDisjoint (fun x=>ball x (r/5)) ∧
        U⊆⋃x∈I,ball x r ∧
        (∀q,((I.filter fun x=>q∈closedBall x (3*r)).card)≤21^(n+2)) ∧
        (∀x,ContDiff ℝ ∞ (χ x)) ∧
        (∀x∈I,∀q,χ x q∈Icc (0:ℝ) 1) ∧
        (∀x∈I,tsupport (χ x)⊆closedBall x (2*r)) ∧
        (∀q,∑ x∈I,χ x q≤1) ∧
        (∀q∈U,∑ x∈I,χ x q=1) ∧
        (∀x∈I,∀q,‖fderiv ℝ (χ x) q‖≤D/r) := by
  obtain ⟨d,hd,hd0⟩:=projectorVariableDenom_lower
  obtain ⟨C,hC,hC0⟩:=projector_truncation_deriv_bounds
  obtain ⟨K,hK,hBump⟩:=projectorVariable_patchBump_bounds n
  let N:ℕ:=21^(n+2)
  let D:=K/d+(1+C)*(N:ℝ)*K/d^2
  refine ⟨D,by dsimp [D];positivity,?_⟩
  intro U hU r hr
  obtain ⟨I,hI,hDisj,hCover,hOverlap⟩:=projectorVariable_actual_equal_cover hU hr
  have hOverlap3 q:((I.filter fun x=>q∈closedBall x (3*r)).card)≤N:=by
    exact_mod_cast hOverlap q
  have hOverlap2 q:((I.filter fun x=>q∈closedBall x (2*r)).card)≤N:=by
    apply le_trans (Finset.card_le_card _ ) (hOverlap3 q)
    intro x hx
    obtain ⟨hxi,hqx⟩:=Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxi,closedBall_subset_closedBall (by linarith) hqx⟩
  obtain ⟨χ,hχ,hχRange,hχSupp,hχSum,hχOne,hχDer⟩:=projectorVariable_actual_partition
    hd hd0 hC hC0 I (fun x=>projectorVariablePatchBump x r) (fun x=>closedBall x (2*r))
    (fun x=>projectorVariable_patchBump_smooth x r) hr hK N
    (fun x _=>(hBump x r hr).1) (fun x _=>(hBump x r hr).2.2.1) hOverlap2
    (fun x _ q=>((hBump x r hr).2.2.2 q).1)
  refine ⟨I,χ,hI,hDisj,hCover,hOverlap3,hχ,hχRange,hχSupp,hχSum,?_,hχDer⟩
  intro q hq
  apply hχOne
  obtain ⟨x,hx⟩:=mem_iUnion.mp (hCover hq)
  obtain ⟨hxI,hqx⟩:=mem_iUnion.mp hx
  exact ⟨x,hxI,(hBump x r hr).2.1 q (ball_subset_closedBall hqx)⟩

end YauGap.Rotation
