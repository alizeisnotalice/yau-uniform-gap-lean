module

public import YauGap.Rotation.ProjectorVariableActualGood
public import YauGap.Rotation.ProjectorCutoffActiveDerivatives

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Separation YauGap.Spectral

namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Actual global discarded cutoff, from local enlarged-ball bumps,
uniform overlap and comparable radii on intersections. -/
theorem projectorVariable_actual_union_cutoff {ι:Type*} (I:ℕ → Finset ι)
    (p:ℕ → ι → V → ℝ) (S:ℕ → ι → Set V) (r:ℕ → ι → ℝ) (bad:ℕ → Set V)
    (N:ℕ) {B K:ℝ} (hB:0≤B) (hK:0≤K)
    (hp:∀i j,ContDiff ℝ ∞ (p i j)) (hr:∀i j,j∈I i → 0<r i j)
    (hS:∀i j,j∈I i → IsClosed (S i j))
    (hSupp:∀i j,j∈I i → tsupport (p i j)⊆S i j)
    (hN:∀i q,((I i).filter fun j=>q∈S i j).card≤N)
    (hComp:∀i j,j∈I i → ∀k∈I i,∀q∈S i j∩S i k,r i j≤K*r i k)
    (hBump:∀i j,j∈I i → ∀q∈S i j,‖fderiv ℝ (p i j) q‖≤B/r i j ∧
      ‖fderiv ℝ (fderiv ℝ (p i j)) q‖≤B/(r i j)^2)
    (hRange:∀i j,j∈I i → ∀q,0≤p i j q)
    (hCover:∀i,∀q∈bad i,∃j∈I i,p i j q=1) :
    ∃ D≥0,∃ψ:ℕ → V → ℝ,(∀i,ContDiff ℝ ∞ (ψ i)) ∧
      (∀i q,ψ i q∈Icc (0:ℝ) 1) ∧ (∀i,∀q∈bad i,ψ i q=1) ∧
      (∀i,tsupport (ψ i)⊆⋃ j∈I i,S i j) ∧
      ∀i j,j∈I i → ∀q∈S i j,‖fderiv ℝ (ψ i) q‖≤D/r i j ∧
        ‖fderiv ℝ (fderiv ℝ (ψ i)) q‖≤D/(r i j)^2 := by
  obtain ⟨C,hC,hTrunc⟩:=projector_truncation_deriv_bounds
  let D₁:=C*((N:ℝ)*B*K)
  let D₂:=C*((N:ℝ)*B*K)^2+C*((N:ℝ)*B*K^2)
  let D:=max D₁ D₂
  have hD:0≤D:=le_trans (by dsimp [D₁];positivity) (le_max_left _ _)
  refine ⟨D,hD,fun i=>projectorUnionCutoff (I i) (p i),?_,?_,?_,?_,?_⟩
  · exact fun i=>projectorUnionCutoff_contDiff _ _ (fun j _=>hp i j)
  · exact fun i q=>projectorUnionCutoff_range _ _ _
  · exact fun i q hq=>projectorUnionCutoff_eq_one _ _ (fun j hj=>hRange i j hj q) (hCover i q hq)
  · exact fun i=>projectorUnionCutoff_tsupport_subset _ _ _ (hS i) (hSupp i)
  · intro i j hj q hq
    have h:=projector_union_cutoff_active_derivatives (I i) (p i) (S i) (r i) N
      hB hC.le hK (fun k _=>(hp i k).of_le (by simp)) (hr i) (hSupp i) (hN i)
      (hComp i) (hBump i) hTrunc j hj q hq
    exact ⟨h.1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (hr i j hj).le),
      h.2.trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

end YauGap.Rotation
