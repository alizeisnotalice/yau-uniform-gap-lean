module

public import YauGap.Limit.SupportedHelmholtzVariation
public import YauGap.Regularity.Identify

/-! # Smoothness in the interior of one side -/

@[expose] public noncomputable section

open MeasureTheory Filter Function Set Metric
open scoped ContDiff Topology

namespace YauGap.Limit

open Regularity YauGap.Extension

variable {n : ℕ} {M O : Set (E (n+2))} {U V : Set (E n)}
    {X : E n → E (n+2)} {f : E (n+2) → ℝ} {hM : Hypersurface M} {c : E n}

theorem helmholtz_small_coercive_ball (hn : 0 < n) (hX : Patch M U X) (hx : c ∈ U)
    (hv : V ∈ 𝓝 c) (lam:ℝ) :
    ∃ r : ℝ, 0 < r ∧ closedBall c r ⊆ U ∧ closedBall c r ⊆ V ∧
      IsCoercive (restrictedForm (variations (closedBall c r)).subtypeL
        (helmholtz (closedBall c r) X lam)) := by
  obtain ⟨R, hR, hk, hB⟩ := exists_coercive_ball hX hn hx lam
  obtain ⟨ρ, hρ, hV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv
  have hi := closedBall_subset_closedBall (x := c) (min_le_left R ρ)
  exact ⟨min R ρ, lt_min hR hρ, hi.trans hk,
    (closedBall_subset_closedBall (min_le_right R ρ)).trans hV, coercive_smaller hX hi hk hB⟩

theorem WeakHelmholtzDirichlet.smooth_interior  {lam:ℝ} (w : WeakHelmholtzDirichlet lam hM O f)
    (hn : 0 < n) (hX : Patch M U X) (hx : c ∈ U) (ho : X c ∈ O) :
    ∃ V : Set (E n), IsOpen V ∧ c ∈ V ∧ V ⊆ U ∧ X '' V ⊆ O ∧
      ∃ g : E n → ℝ, ContDiff ℝ ∞ g ∧
        (fun z => w.u (X z)) =ᵐ[volume.restrict V] g := by
  have hpre : X ⁻¹' O ∈ 𝓝 c := hX.2.1.continuousOn.continuousAt
    (hX.1.mem_nhds hx) (w.isOpen.mem_nhds ho)
  obtain ⟨r, hr, hk, hd, hB⟩ := helmholtz_small_coercive_ball hn hX hx hpre lam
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
  let A := ContinuousLinearMap.id ℝ (E n)
  obtain ⟨p, hp⟩ := w.exists_jet_family hX hk A b.contDiff b.hasCompactSupport hU
  have hD : ParamSide (closedBall c r) (closedBall c r) X O :=
    fun _ hx' => iff_of_true (hd (interior_subset hx')) hx'

  have ha : ∀ᶠ h in 𝓝 (0 : E n), ∀ x ∈ interior (closedBall c r),
      shift b (A h) x ∈ interior (closedBall c r) ↔ x ∈ interior (closedBall c r) := by
    filter_upwards [eventually_shift_regular b.contDiff b.hasCompactSupport] with h hr' x hx'
    have hm := mapsTo_iff_image_subset.mpr (shift_image_eq hs hr'.1.injective hr'.2.1).subset
    exact iff_of_true (hm hx') hx'
  have hsm := w.smooth_jet_family hX Subset.rfl hk hD A b.contDiff b.hasCompactSupport hs ha hB hp
  have he := eventually_shift_patch hX b.contDiff b.hasCompactSupport hU
  have ht : ∀ᶠ h in 𝓝 (0 : E n), ∀ᵐ x : closedBall c r ∂jetMeasure (closedBall c r),
      x.val ∈ ball c b.rIn → valueSlot (p h x) = w.u (X (x.val + h)) := by
    filter_upwards [hp, he] with h hlim hh
    filter_upwards [jet_value_ae_of_surfaceL2_tendsto hM hh hk w.seq w.smooth hlim w.values]
      with x hx' hy
    rw [hx', comp_apply, shift, b.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]
  obtain ⟨V, hvo, hv, hV, hrep⟩ :=
    exists_local_smooth_ae_of_contDiffAt_jetTranslationFamily
      (u := fun z => w.u (X z)) (isCompact_closedBall c r) isOpen_ball hi
      (mem_ball_self b.rIn_pos) hsm ht
  exact ⟨V, hvo, hv, hV.trans (hi.trans hk), image_subset_iff.mpr (hV.trans (hi.trans hd)), hrep⟩

end YauGap.Limit
