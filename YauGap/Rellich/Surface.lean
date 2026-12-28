module

public import YauGap.Poincare.Surface
public import YauGap.RayleighRellich
public import YauGap.Rellich.Cover
public import YauGap.Rellich.FiniteMeans

/-! # Finite approximation on the hypersurface -/

@[expose] public noncomputable section

namespace YauGap.Rellich

open Metric MeasureTheory Set Poincare
open scoped ContDiff

variable {n : ℕ} {M : Set (E (n + 2))} {U : Set (E n)} {X : E n → E (n + 2)}

/-- Multiplicity is unchanged when a finite collection of chart balls is mapped
to the surface by a regular chart that is one-to-one on their union. -/
theorem overlap_chart_images (hpatch : Patch M U X) {s : Finset (E n)} {r : ℝ} (hr : 0 < r)
    (hsep : (↑s : Set (E n)).Pairwise (fun y z => r / 2 ≤ dist y z))
    (hsub : ∀ y ∈ s, closedBall y r ⊆ U)
    (t : Finset (E n)) (ht : t ⊆ s) (x : E (n + 2))
    (hx : ∀ y ∈ t, x ∈ X '' closedBall y r) : t.card ≤ 5 ^ n := by
  rcases t.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  obtain ⟨z, hz, rfl⟩ := hx y hy
  refine overlap_card_le hr hsep t ht z ?_
  intro v hv
  obtain ⟨w, hw, hX⟩ := hx v hv
  have hwz : (⟨w, hsub v (ht hv) hw⟩ : U) = ⟨z, hsub y (ht hy) hz⟩ :=
    hpatch.2.2.2.1.injective hX
  have heq : w = z := congrArg Subtype.val hwz
  exact heq ▸ hw

theorem integrable_test_pair (hM : Hypersurface M) (f : E (n+2) → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    Integrable f (surfaceMeasure M) ∧ Integrable (fun x => f x ^ 2) (surfaceMeasure M) :=
  ⟨surface_integrable_of_continuousOn hM hf.continuous.continuousOn,
   surface_integrable_of_continuousOn hM (hf.continuous.pow 2).continuousOn⟩

/-- The finite means property holds on a neighborhood of each chart point. -/
theorem finiteMeans_patch (hM : Hypersurface M) (hpatch : Patch M U X)
    {u : E n} (hu : u ∈ U) :
    ∃ O, IsOpen O ∧ X u ∈ O ∧ MeasurableSet (M ∩ O) ∧
      FiniteMeans (surfaceMeasure M) (ContDiff ℝ ∞) (dirichletEnergy M) (M ∩ O) := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  obtain ⟨R, hR, hRU, C, hC, hv⟩ := exists_chart_subball_variance_le hM hpatch hu
  have hsub : closedBall u (R/2) ⊆ U := (closedBall_subset_closedBall (half_le_self hR.le)).trans hRU
  obtain ⟨O, ho, hxu, heq⟩ :=
    exists_open_of_patch_ball hpatch (half_pos hR) (ball_subset_closedBall.trans hsub)
  have hm := hM.1.measurableSet.inter ho.measurableSet
  refine ⟨O, ho, hxu, hm, ?_⟩
  refine finiteMeans_of_variance_cover (ι := E n) hm (fun f x => ‖surfaceGradient M f x‖^2)
    (integrable_test_pair hM) ?_ (5^n) ?_
  · intro f hf
    exact ⟨integrable_surfaceGradient_sq hM (hf.of_le (by simp)), fun _ => sq_nonneg _, rfl⟩
  intro η hη
  obtain ⟨b, hb, hbη⟩ := exists_small_square hC.le hη
  let r := min b (R/2)
  have hr : 0 < r := lt_min hb (half_pos hR)
  have hcoeff : C * r^2 ≤ η := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr.le (min_le_left _ _) 2) hC.le).trans hbη
  obtain ⟨s, hs, hcov, hsep⟩ := exists_separated_cover (isCompact_closedBall u (R/2)) hr
  have hin (y : E n) (hy : y ∈ s) : closedBall y r ⊆ closedBall u R := by
    intro z hz
    apply mem_closedBall.mpr
    refine (dist_triangle z y u).trans ?_
    have h1 : dist z y ≤ R/2 := (mem_closedBall.mp hz).trans (min_le_right _ _)
    exact (add_le_add h1 (mem_closedBall.mp (hs hy))).trans_eq (add_halves R)
  refine ⟨s, fun y => X '' closedBall y r, ?_, ?_,
    overlap_chart_images hpatch hr hsep (fun y hy => (hin y hy).trans hRU), ?_⟩
  · intro y hy
    exact ⟨(hv hr (hin y hy)).1.measurableSet, (hv hr (hin y hy)).2.1⟩
  · intro x hx
    obtain ⟨v, hv', rfl⟩ := heq.symm.subset hx
    obtain ⟨y, hy, hvy⟩ := hcov v (ball_subset_closedBall hv')
    exact ⟨y, hy, v, ball_subset_closedBall hvy, rfl⟩
  · intro y hy f hf
    exact ((hv hr (hin y hy)).2.2 f hf).trans
      (mul_le_mul_of_nonneg_right hcoeff (integral_nonneg fun _ => sq_nonneg _))

/-- For any fixed surface, finitely many averages suffice at each tolerance. -/
theorem surface_finiteMeans (hM : Hypersurface M) :
    FiniteMeans (surfaceMeasure M) (ContDiff ℝ ∞) (dirichletEnergy M) M := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  apply finiteMeans_of_compact hM.1 (integrable_test_pair hM)
  intro x hx
  obtain ⟨U, X, hpatch, u, hu, rfl⟩ := hM.2.2.2.1 x hx
  exact finiteMeans_patch hM hpatch hu

end YauGap.Rellich
