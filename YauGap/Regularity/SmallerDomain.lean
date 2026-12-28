module

public import YauGap.Regularity.Coercive

/-! # Coercivity on a compact portion of a small ball -/

@[expose] public noncomputable section

namespace YauGap.Regularity

open MeasureTheory Function Set
open scoped ContDiff

variable {n : ℕ} {M : Set (E (n+2))} {U K L : Set (E n)} {X : E n → E (n+2)}
    {f : E n → ℝ} {x : E n} {a : ℝ}

theorem jet_zero (hx : x ∉ tsupport f) : jet f x = 0 := by
  rw [jet, image_eq_zero_of_notMem_tsupport hx, gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]
  rfl

theorem integral_on_support {g : E n → ℝ} (hk : K ⊆ L) (hg : ∀ x ∉ K, g x = 0) :
    (∫ x in K, g x) = ∫ x in L, g x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hg,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hg x (mt (@hk x) hx))]

variable [CompactSpace K] [CompactSpace L]

theorem jetL2_norm_sq_smaller (hk : K ⊆ L)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ interior K) :
    ‖jetL2 K f‖ ^ 2 = ‖jetL2 L f‖ ^ 2 := by
  rw [jetL2_norm_sq (fun _ _ => hf.contDiffAt), jetL2_norm_sq (fun _ _ => hf.contDiffAt)]
  exact integral_on_support hk (fun x hx => by
    rw [← norm_jet_sq, jet_zero (fun h => hx (interior_subset (hs h))), norm_zero, zero_pow
      (by decide : 2 ≠ 0)])

theorem helmholtz_smaller (hX : Patch M U X) (hk : K ⊆ L) (hl : L ⊆ U)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ interior K) :
    helmholtz K X a (jetL2 K f) (jetL2 K f) =
      helmholtz L X a (jetL2 L f) (jetL2 L f) := by
  rw [helmholtz_jetL2 hX (hk.trans hl) a (fun _ _ => hf.contDiffAt)
      (fun _ _ => hf.contDiffAt),
    helmholtz_jetL2 hX hl a (fun _ _ => hf.contDiffAt) (fun _ _ => hf.contDiffAt)]
  apply integral_on_support hk
  intro x hx
  rw [jet_zero (fun h => hx (interior_subset (hs h)))]
  simp [jetPairing]

theorem coercive_smaller (hX : Patch M U X) (hk : K ⊆ L) (hl : L ⊆ U)
    (hB : IsCoercive (restrictedForm (variations L).subtypeL (helmholtz L X a))) :
    IsCoercive (restrictedForm (variations K).subtypeL (helmholtz K X a)) := by
  obtain ⟨d, hd, h⟩ := hB
  apply coercive_on_variations hd
  intro φ hφ hs
  have ht := smooth_mem_variations hφ (hs.trans (interior_mono hk))
  have hp := h ⟨jetL2 L φ, ht⟩
  rw [helmholtz_smaller hX hk hl hφ hs, jetL2_norm_sq_smaller hk hφ hs, pow_two, ← mul_assoc]
  exact hp

end YauGap.Regularity
