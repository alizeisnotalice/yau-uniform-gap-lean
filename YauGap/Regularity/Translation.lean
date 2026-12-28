module

public import YauGap.Definitions
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public noncomputable section

open scoped ContDiff MeasureTheory Pointwise Topology
open Filter MeasureTheory Metric Set

namespace YauGap.Regularity

variable {n : ℕ}

/-- Positive translation acts on Lebesgue `L²` by a real linear isometry. -/
def l2TranslationIsometry (h : E n) :
    Lp ℝ 2 (volume : Measure (E n)) →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (E n)) :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x => x + h) (measurePreserving_add_right volume h)

/-- The `L²` class of `x ↦ u (x + h)`. -/
def l2Translation (h : E n) (u : Lp ℝ 2 (volume : Measure (E n))) :
    Lp ℝ 2 (volume : Measure (E n)) :=
  l2TranslationIsometry h u

theorem l2Translation_ae (h : E n) (u : Lp ℝ 2 (volume : Measure (E n))) :
    (l2Translation h u : E n → ℝ) =ᵐ[volume] fun x => u (x + h) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume h)

@[simp] theorem l2Translation_zero (u : Lp ℝ 2 (volume : Measure (E n))) :
    l2Translation 0 u = u := by
  apply Lp.ext
  simpa only [add_zero] using l2Translation_ae 0 u

@[simp] theorem norm_l2Translation (h : E n) (u : Lp ℝ 2 (volume : Measure (E n))) :
    ‖l2Translation h u‖ = ‖u‖ :=
  (l2TranslationIsometry h).norm_map u

/-- For bounded translation parameters, all translates vanish off a fixed compact set. -/
theorem exists_isCompact_eventually_l2Translation_eq_zero_off
    {u : Lp ℝ 2 (volume : Measure (E n))} {K : Set (E n)} (hK : IsCompact K)
    (hu : ∀ᵐ x ∂volume, x ∉ K → u x = 0) :
    ∃ S : Set (E n), IsCompact S ∧ K ⊆ S ∧
      ∀ᶠ h in 𝓝 (0 : E n), ∀ᵐ x ∂volume, x ∉ S → l2Translation h u x = 0 := by
  refine ⟨K + closedBall 0 1, hK.add (isCompact_closedBall 0 1), ?_, ?_⟩
  · intro x hx
    exact ⟨x, hx, 0, by simp, by simp⟩
  · filter_upwards [ball_mem_nhds (0 : E n) zero_lt_one] with h hh
    have hh' : -h ∈ closedBall (0 : E n) 1 := by
      rw [mem_closedBall, dist_zero_right, norm_neg]
      exact (mem_ball_zero_iff.mp hh).le
    filter_upwards [l2Translation_ae h u,
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hu] with x hx hu' hxS
    rw [hx]
    apply hu'
    intro hxK
    exact hxS ⟨x + h, hxK, -h, hh', by simp⟩

end YauGap.Regularity
