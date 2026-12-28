module

public import YauGap.Regularity.Orbit
public import YauGap.Regularity.Identify
public import YauGap.Regularity.Global

/-! # Interior smoothness for weak spectral solutions on an embedded hypersurface -/

@[expose] public noncomputable section

namespace YauGap.Regularity.WeakSolution

open MeasureTheory Filter Function Set Metric
open scoped ContDiff Topology

variable {n : ℕ} {M : Set (E (n+2))} {U : Set (E n)} {X : E n → E (n+2)}
    {a : ℝ} {u : Lp ℝ 2 (surfaceMeasure M)} {v : Lp (E (n+2)) 2 (surfaceMeasure M)}
    {hM : Hypersurface M} {c : E n}

/-- Compactly supported changes of chart translate the solution on the inner ball.
The parameter derivatives are obtained by inverting the coercive form, before
any differentiability of the weak solution is known. -/
theorem chartwise (w : WeakSolution hM a u v) (hn : 0 < n) (hX : Patch M U X)
    (hc : c ∈ U) :
    ∃ V : Set (E n), IsOpen V ∧ c ∈ V ∧ V ⊆ U ∧ ∃ f : E n → ℝ, ContDiff ℝ ∞ f ∧
      (fun z => u (X z)) =ᵐ[volume.restrict V] f := by
  obtain ⟨r, hr, hk, hB⟩ := exists_coercive_ball hX hn hc a
  let b : ContDiffBump c :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hs : tsupport b ⊆ interior (closedBall c r) := by
    rw [b.tsupport_eq]
    exact (closedBall_subset_ball (show b.rOut < r by change r/2 < r; linarith)).trans
      (interior_maximal ball_subset_closedBall isOpen_ball)
  have hi : ball c b.rIn ⊆ closedBall c r :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by change r/4 ≤ r; linarith))
  have hU := hs.trans (interior_subset.trans hk)
  obtain ⟨p, hp⟩ := w.exists_shift_limits hX hk b.contDiff b.hasCompactSupport hU
  have hsm := w.smooth_shift_limit hX hk b.contDiff b.hasCompactSupport hs hB hp
  have he := eventually_shift_patch hX b.contDiff b.hasCompactSupport hU
  have ht : ∀ᶠ h in 𝓝 (0 : E n), ∀ᵐ x : closedBall c r ∂jetMeasure (closedBall c r),
      x.val ∈ ball c b.rIn → valueSlot (p h x) = u (X (x.val + h)) := by
    filter_upwards [hp, he] with h hlim hh
    filter_upwards [jet_value_ae_of_surfaceL2_tendsto hM hh hk w.seq w.smooth hlim w.values]
      with x hx hx'
    rw [hx, comp_apply, shift, b.one_of_mem_closedBall (ball_subset_closedBall hx'), one_smul]
  obtain ⟨V, ho, hmem, hV, hrep⟩ :=
    exists_local_smooth_ae_of_contDiffAt_jetTranslationFamily
      (u := fun z => u (X z)) (isCompact_closedBall c r) isOpen_ball hi
      (mem_ball_self b.rIn_pos) hsm ht
  exact ⟨V, ho, hmem, hV.trans (hi.trans hk), hrep⟩

/-- Every weak spectral solution in the closed graph of the surface gradient
has an ambient smooth representative. -/
theorem smooth_representative (w : WeakSolution hM a u v) (hn : 0 < n) :
    ∃ F : E (n+2) → ℝ, ∃ hF : ContDiff ℝ ∞ F, surfaceL2 hM F hF.continuous = u := by
  exact exists_surfaceL2_eq_of_chartwise_smooth_ae hM u
    (fun _ _ hX _ hc => w.chartwise hn hX hc)

end YauGap.Regularity.WeakSolution
