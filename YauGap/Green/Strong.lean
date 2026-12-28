module

public import YauGap.Green.Ambient
public import YauGap.Green.Spectrum

/-! # The weak equation for a smooth representative is the classical one -/

@[expose] public noncomputable section

namespace YauGap.Green

open MeasureTheory Geometry Filter Function Set
open scoped Topology ContDiff InnerProductSpace

variable {n : ℕ} {M : Set (E (n+2))} {a : ℝ} {f : E (n+2) → ℝ}

theorem eigenfunction_of_weak (hM : Hypersurface M) (hf : ContDiff ℝ ∞ f)
    (hw : ∀ g, ContDiff ℝ ∞ g → dirichletForm M f g = a * surfaceInner M f g) :
    IsLaplacian M f (fun x => -(a * f x)) := by
  obtain ⟨L, hL, hΔ⟩ := exists_smooth_laplacian hM hf
  let r (x : E (n+2)) := L x + a * f x
  have hr : ContDiff ℝ ∞ r := hL.add (contDiff_const.mul hf)
  have hid := green_first hM hf hL.continuous.continuousOn hΔ hr
  rw [hw r hr, surfaceInner, ← integral_const_mul] at hid
  have hmass : surfaceMass M r = 0 := by
    have hi : Integrable (fun x => r x * L x) (surfaceMeasure M) :=
      surface_integrable_of_continuousOn hM (hr.continuous.mul hL.continuous).continuousOn
    have hj : Integrable (fun x => a * (f x * r x)) (surfaceMeasure M) :=
      surface_integrable_of_continuousOn hM
        (continuous_const.mul (hf.continuous.mul hr.continuous)).continuousOn
    calc
      _ = ∫ x, r x * L x + a * (f x * r x) ∂surfaceMeasure M := by
        apply integral_congr_ae
        filter_upwards with x
        change (L x + a * f x) ^ 2 = (L x + a * f x) * L x + a * (f x * (L x + a * f x))
        ring
      _ = 0 := by rw [integral_add hi hj, hid, add_neg_cancel]
  intro U X h u hu
  have hx := Area.patch_image_subset h (Subset.refl U) (mem_image_of_mem X hu)
  have hz : r (X u) = 0 := by
    by_contra hn
    exact (surfaceMass_pos hM hr.continuous hx hn).ne hmass.symm
  exact (hΔ U X h u hu).trans (eq_neg_of_add_eq_zero_left hz)

theorem mem_of_smooth_weak (hM : Hypersurface M) (ha : 0 < a) (hf : ContDiff ℝ ∞ f)
    (hm : 0 < surfaceMass M f)
    (hw : ∀ g, ContDiff ℝ ∞ g → dirichletForm M f g = a * surfaceInner M f g) :
    a ∈ positiveSpectrum M := by
  refine mem_of_eigenfunction ha hf ?_ (eigenfunction_of_weak hM hf hw)
  by_contra! hzero
  apply hm.ne'
  apply integral_eq_zero_of_ae
  have hμ : ∀ᵐ x ∂surfaceMeasure M, x ∈ M := ae_restrict_mem hM.1.measurableSet
  filter_upwards [hμ] with x hx
  change (f x) ^ 2 = (0 : ℝ)
  simp [hzero x hx]

/-- Attainment by a smooth test suffices for the least positive chart eigenvalue. -/
theorem least_of_smooth_minimizer (hM : Hypersurface M) (hn : 0 < n)
    (hf : RayleighTest M f) (hmin : rayleighQuotient M f = firstRayleighValue M) :
    IsLeast (positiveSpectrum M) (firstRayleighValue M) :=
  ⟨mem_of_smooth_weak hM (firstRayleighValue_pos hM hn) hf.1 hf.2.2
    (dirichletForm_eq_of_rayleigh_minimizer hM hf hmin),
    fun _ ha => firstRayleighValue_le_of_mem hM ha⟩

theorem least_iff_attained (hM : Hypersurface M) (hn : 0 < n) :
    IsLeast (positiveSpectrum M) (firstRayleighValue M) ↔
      ∃ f, RayleighTest M f ∧ rayleighQuotient M f = firstRayleighValue M := by
  constructor
  · intro hl
    obtain ⟨f, hf, he, _⟩ := rayleigh_of_mem hM hl.1
    exact ⟨f, hf, he⟩
  · rintro ⟨f, hf, he⟩
    exact least_of_smooth_minimizer hM hn hf he

end YauGap.Green
