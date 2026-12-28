module

public import YauGap.Extension.EquatorIntegral

/-! # Convergence of the full jets of the extensions across the equator -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Function
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Extension

open Harmonic Geometry

variable {n : ℕ} {i : E (n+2) →ₗᵢ[ℝ] E ((n+1)+2)} {D : Set (E (n+2))}
  {f g : E (n+2) → ℝ}

theorem limit_of_norm_sub_le {A B : Type*}
    [NormedAddCommGroup A] [CompleteSpace A] [NormedAddCommGroup B]
    {a : ℕ → A} {b : ℕ → B} (hb : CauchySeq b)
    (hle : ∀ j k, ‖a j - a k‖ ^ 2 ≤ ‖b j - b k‖ ^ 2) :
    ∃ x : A, Tendsto a atTop (𝓝 x) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (cauchySeq_iff_tendsto_dist_atTop_0.mp hb) (fun _ => dist_nonneg)
    (fun p => by
      rw [dist_eq_norm, dist_eq_norm]
      exact le_of_sq_le_sq (hle p.1 p.2) (norm_nonneg _))

theorem sideJet_diff (D : Set (E (n+2))) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    sideJetL2 D (fun x => f x - g x) (hf.sub hg) = sideJetL2 D f hf - sideJetL2 D g hg := by
  have h := sideJetL2_add (D := D) (hf.sub hg) hg
  symm
  apply sub_eq_iff_eq_add.mpr
  simpa only [sub_add_cancel] using h

theorem supported_diff {u : E (n+2) → ℝ}
    (hf : sideSupported D (fun x => f x - u x))
    (hg : sideSupported D (fun x => g x - u x)) :
    sideSupported D (fun x => f x - g x) := by
  rintro x ⟨ht, hx⟩
  by_contra h
  have hf' := notMem_tsupport_iff_eventuallyEq.mp
    (show x ∉ tsupport (fun y => f y - u y) from fun h' => h (hf ⟨h',hx⟩))
  have hg' := notMem_tsupport_iff_eventuallyEq.mp
    (show x ∉ tsupport (fun y => g y - u y) from fun h' => h (hg ⟨h',hx⟩))
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) ht
  filter_upwards [hf',hg'] with y hy hz
  exact sub_eq_zero.mpr ((sub_eq_zero.mp hy).trans (sub_eq_zero.mp hz).symm)

theorem equator_norm_sub (hi : i '' unitSphere n = equator (n+1))
    (hE : Hypersurface (equator (n+1))) (hD : MeasurableSet D)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hs : sideSupported D (fun x => f x - g x)) :
    ‖surfaceL2 hE (roundLift i f) (smooth_roundLift i hf).continuous -
      surfaceL2 hE (roundLift i g) (smooth_roundLift i hg).continuous‖ ^ 2 +
    ‖surfaceGradientL2 hE (roundLift i f) ((smooth_roundLift i hf).of_le (by simp)) -
      surfaceGradientL2 hE (roundLift i g) ((smooth_roundLift i hg).of_le (by simp))‖ ^ 2 =
      ‖sideJetL2 D f hf - sideJetL2 D g hg‖ ^ 2 := by
  rw [surfaceL2_norm_sub_sq, surfaceGradientL2_norm_sub_sq, ← sideJet_diff]
  exact supported_side_norm hi hD (hf.sub hg) hs

theorem equator_limit (hi : i '' unitSphere n = equator (n+1))
    (hE : Hypersurface (equator (n+1))) (hD : MeasurableSet D)
    {s : ℕ → E (n+2) → ℝ} (hs : ∀ j, ContDiff ℝ ∞ (s j))
    (hsup : ∀ j, sideSupported D (fun x => s j x - f x))
    {p : SideJetSpace D}
    (hp : Tendsto (fun j => sideJetL2 D (s j) (hs j)) atTop (𝓝 p)) :
    ∃ u : Lp ℝ 2 (surfaceMeasure (equator (n+1))),
    ∃ v : Lp (E ((n+1)+2)) 2 (surfaceMeasure (equator (n+1))),
      Tendsto (fun j => surfaceL2 hE (roundLift i (s j)) (smooth_roundLift i (hs j)).continuous)
        atTop (𝓝 u) ∧
      Tendsto (fun j => surfaceGradientL2 hE (roundLift i (s j))
        ((smooth_roundLift i (hs j)).of_le (by simp))) atTop (𝓝 v) := by
  let A j := surfaceL2 hE (roundLift i (s j)) (smooth_roundLift i (hs j)).continuous
  let B j := surfaceGradientL2 hE (roundLift i (s j)) ((smooth_roundLift i (hs j)).of_le (by simp))
  have he (j k) := equator_norm_sub hi hE hD (hs j) (hs k) (supported_diff (hsup j) (hsup k))
  obtain ⟨u, hu⟩ := limit_of_norm_sub_le (a := A) hp.cauchySeq
    (fun j k => (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (he j k))
  obtain ⟨v, hv⟩ := limit_of_norm_sub_le (a := B) hp.cauchySeq
    (fun j k => (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (he j k))
  exact ⟨u, v, hu, hv⟩

end YauGap.Extension
