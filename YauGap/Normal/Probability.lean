module

public import YauGap.Normal.Full
public import YauGap.Normal.First
public import YauGap.Intrinsic.SelectionSequence

/-! # Transfer of a unit trace to probability area -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ContDiff

namespace YauGap.Normal

open Geometry Resolvent Intrinsic

variable {n : ℕ} {M : Set (E (n+2))}

theorem probability_lift (hM : Hypersurface M) (x : testSpace hM) (hx : ‖embed hM x‖ = 1)
    {s : ℝ} (hs : 0 < s) :
    ∃ f : E (n+2) → ℝ, ∃ hf : ContDiff ℝ ∞ f,
      (∫ q, f q ∂surfaceMeasure M) = 0 ∧ surfaceMass M f = area M ∧
      (dirichletEnergy M f - (n:ℝ)/2 * surfaceMass M f) / area M = B hM x x ∧
      ‖reflection hM s (surfaceL2 hM f hf.continuous)‖^2 / area M =
        ‖(2:ℝ) • (inverseNormal hM).P s (embed hM x) - embed hM x‖^2 := by
  obtain ⟨a,ha,hxa⟩ := represent hM x
  have hval : (embed hM x).val = surfaceL2 hM a ha.continuous := by
    change x.val.fst = _
    rw [hxa, smoothPair_fst]
  have hm : surfaceMass M a = 1 := by
    rw [← surfaceL2_norm_sq hM ha.continuous, ← hval]
    change ‖embed hM x‖^2 = 1
    rw [hx,one_pow]
  have hA := area_pos hM
  let c := Real.sqrt (area M)
  have hc : c ^ 2 = area M := Real.sq_sqrt hA.le
  refine ⟨fun q => c * a q,contDiff_const.mul ha,?_,?_,?_,?_⟩
  · rw [integral_const_mul, repr_mean hM hxa, mul_zero]
  · rw [surfaceMass_mul hM ha.continuous, hc, hm, mul_one]
  · rw [dirichletEnergy_mul hM (ha.of_le (by simp)),
      surfaceMass_mul hM ha.continuous, hc, B_eq hM hxa hxa, thresholdForm,
      dirichletForm_self, surfaceInner_self]
    field_simp [hA.ne']
  · rw [surfaceL2_mul hM ha.continuous, ← hval, map_smul, reflection_centered hM hs,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hc, mul_div_cancel_left₀ _ hA.ne']
    rfl

end YauGap.Normal
