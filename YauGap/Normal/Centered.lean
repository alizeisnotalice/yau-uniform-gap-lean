module

public import YauGap.Resolvent.FullL2
public import YauGap.Limit.PoissonJet

/-! # Centering in the actual area space -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Function
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Normal

open Resolvent Limit

variable {n : ℕ} {M : Set (E (n+2))}

def centered (hM : Hypersurface M) : Submodule ℝ (ScalarL2 M) :=
  (ℝ ∙ surfaceOneL2 hM)ᗮ

instance complete_centered (hM : Hypersurface M) : CompleteSpace (centered hM) :=
  (Submodule.isClosed_orthogonal _).isComplete.completeSpace_coe

theorem centered_iff (hM : Hypersurface M) (x : ScalarL2 M) :
    x ∈ centered hM ↔ ⟪x,surfaceOneL2 hM⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_left

theorem centered_mean (hM : Hypersurface M) (x : centered hM) :
    (∫ y, x.val y ∂surfaceMeasure M) = 0 := by
  have hz := (centered_iff hM x.val).mp x.property
  rw [L2.inner_def] at hz
  refine (integral_congr_ae ?_).trans hz
  filter_upwards [surfaceL2_ae hM (fun _ => 1) continuous_const] with y hy
  change x.val y = ⟪x.val y, surfaceL2 hM (fun _ => 1) continuous_const y⟫_ℝ
  rw [hy, RCLike.inner_apply']
  simp

theorem scalar_eq_zero_of_tests (hM : Hypersurface M) {x : ScalarL2 M}
    (ht : ∀ f : E (n+2) → ℝ, ∀ hf : ContDiff ℝ ∞ f,
      ⟪x,surfaceL2 hM f hf.continuous⟫_ℝ = 0) : x = 0 := by
  have hmem : x ∈ scalarClosure hM := by rw [scalarClosure_eq_top]; exact Submodule.mem_top
  have hclosed : IsClosed {y : ScalarL2 M | ⟪x,y⟫_ℝ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  refine closure_minimal (s := ((smoothGraph hM).map (fstL M).toLinearMap : Set (ScalarL2 M)))
    ?_ hclosed hmem
  rintro _ ⟨_, ⟨f,hf,rfl⟩,rfl⟩
  exact ht f hf

theorem const_surfaceL2 (hM : Hypersurface M) (c : ℝ) :
    surfaceL2 hM (fun _ => c) continuous_const = c • surfaceOneL2 hM := by
  simpa only [mul_one, surfaceOneL2] using
    surfaceL2_mul hM (f := fun _ => 1) continuous_const c

theorem center_test_inner (hM : Hypersurface M) (x : centered hM)
    (f : E (n+2) → ℝ) (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ⟪x.val,surfaceL2 hM (fun y => f y - c) (hf.continuous.sub continuous_const)⟫_ℝ =
      ⟪x.val,surfaceL2 hM f hf.continuous⟫_ℝ := by
  rw [surfaceL2_sub hM hf.continuous (show Continuous (fun _ : E (n+2) => c) from continuous_const), const_surfaceL2, inner_sub_right, real_inner_smul_right,
    (centered_iff hM x.val).mp x.property, mul_zero, sub_zero]

end YauGap.Normal
