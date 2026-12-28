module

public import YauGap.Regularity.WeakChart
public import YauGap.Regularity.ShiftForm

/-! # Smooth motion of a weak solution under compactly supported coordinate shifts -/

@[expose] public noncomputable section

namespace YauGap.Regularity

open MeasureTheory Filter Function Set
open scoped ContDiff Topology

variable {n : ℕ} {M : Set (E (n+2))} {U K : Set (E n)} {X : E n → E (n+2)}
    {a : ℝ} {u : Lp ℝ 2 (surfaceMeasure M)} {v : Lp (E (n+2)) 2 (surfaceMeasure M)}
    {hM : Hypersurface M} {η : E n → ℝ}

theorem shift_sub_support (f : E n → ℝ) (h : E n) :
    tsupport (fun x => f (shift η h x) - f x) ⊆ tsupport η := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  exact hx (sub_eq_zero.mpr (congrArg f (shift_off hn h)))

theorem shift_sub_smooth {f : E n → ℝ} {h : E n} (hs : tsupport η ⊆ interior K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) (hg : ∀ x ∈ K, ContDiffAt ℝ ∞ (f ∘ shift η h) x) :
    ContDiff ℝ ∞ (fun x => f (shift η h x) - f x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport η
  · have hk := interior_subset (hs hx)
    exact (hg x hk).sub (hf x hk)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx] with y hy
    exact sub_eq_zero.mpr (congrArg f (shift_off hy h))

namespace WeakSolution

variable (w : WeakSolution hM a u v) [CompactSpace K]

theorem exists_shift_limits (hX : Patch M U X) (hk : K ⊆ U)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ U) :
    ∃ p : E n → JetSpace K, ∀ᶠ h in 𝓝 (0 : E n),
      Tendsto (fun j => jetL2 K (w.seq j ∘ (X ∘ shift η h))) atTop (𝓝 (p h)) := by
  classical
  have hh (h : E n) : ∃ z : JetSpace K, Patch M U (X ∘ shift η h) →
      Tendsto (fun j => jetL2 K (w.seq j ∘ (X ∘ shift η h))) atTop (𝓝 z) := by
    by_cases h' : Patch M U (X ∘ shift η h)
    · obtain ⟨z, hz⟩ := exists_pullback_limit hM h' hk w.seq w.smooth w.values w.grads
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun H => (h' H).elim⟩
  choose p hp using hh
  exact ⟨p, (eventually_shift_patch hX hη hc hs).mono fun h hh' => hp h hh'⟩

theorem smooth_shift_limit (hX : Patch M U X) (hk : K ⊆ U)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ interior K)
    (hB : IsCoercive (restrictedForm (variations K).subtypeL (helmholtz K X a)))
    {p : E n → JetSpace K} (hp : ∀ᶠ h in 𝓝 (0 : E n),
      Tendsto (fun j => jetL2 K (w.seq j ∘ (X ∘ shift η h))) atTop (𝓝 (p h))) :
    ContDiffAt ℝ ∞ p 0 := by
  have hU := hs.trans (interior_subset.trans hk)
  have hreg := eventually_shift_patch hX hη hc hU
  have hz := hp.self_of_nhds
  rw [shift_zero, comp_id] at hz
  refine smooth_affine_solution (variations K).subtypeL (p 0) p
    (smooth_shift_helmholtz hX hk a hη hc hU) ?_ ?_ ?_
  · simpa only [shift_zero, comp_id] using hB
  · filter_upwards [hp, hreg] with h hlim hh
    refine affine_of_smooth_approximation hz hlim
      (fun j => smooth_comp_chart hX hk (w.smooth j))
      (fun j => smooth_comp_chart hh hk (w.smooth j)) ?_ ?_
    · exact fun j => shift_sub_smooth (f := w.seq j ∘ X) (h := h) hs
        (smooth_comp_chart hX hk (w.smooth j)) (smooth_comp_chart hh hk (w.smooth j))
    · exact fun j => (shift_sub_support (η := η) (w.seq j ∘ X) h).trans hs
  · exact (hp.and hreg).mono fun _ hh => w.localized hh.2 hk hh.1

end WeakSolution

end YauGap.Regularity
