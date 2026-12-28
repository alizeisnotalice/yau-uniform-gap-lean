module

public import YauGap.Normalization.SurfaceDefect

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory ENNReal
open MeasureTheory Set

namespace YauGap.Normalization

open Intrinsic

variable {n : ℕ} {M : Set (E (n+2))}

/-- Polarization of the actual centered intrinsic defect on area probability. -/
def centeredSurfacePair (M : Set (E (n+2))) (f g : E (n+2) → ℝ) : ℝ :=
  (dirichletForm M f g - ((n:ℝ)/2)*surfaceInner M f g)/area M +
    ((n:ℝ)/2)*(∫ x, f x ∂areaProbability M)*(∫ x, g x ∂areaProbability M)

theorem centeredSurfacePair_self (hM : Hypersurface M) (f : E (n+2) → ℝ) :
    centeredSurfacePair M f f = centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) f := by
  rw [centeredIntrinsicDefect_areaProbability hM]
  unfold centeredSurfacePair dirichletEnergy dirichletForm surfaceMass surfaceInner
  simp only [real_inner_self_eq_norm_sq, ← pow_two]
  ring

theorem centeredSurfacePair_quadratic (hM : Hypersurface M)
    {f g : E (n+2) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (t : ℝ) :
    centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) (fun x => f x+t*g x) =
      centeredSurfacePair M f f + 2*t*centeredSurfacePair M f g + t^2*centeredSurfacePair M g g := by
  rw [centeredSurfacePair_self hM f,centeredSurfacePair_self hM g,
    centeredIntrinsicDefect_areaProbability hM,centeredIntrinsicDefect_areaProbability hM,
    centeredIntrinsicDefect_areaProbability hM,dirichletEnergy_add_mul hM (hf.of_le (by simp))
      (hg.of_le (by simp)),surfaceMass_add_mul hM hf.continuous hg.continuous]
  have hfI : Integrable f (areaProbability M) :=
    (surface_integrable_of_continuousOn hM hf.continuous.continuousOn).smul_measure ENNReal.ofReal_ne_top
  have hgI : Integrable g (areaProbability M) :=
    (surface_integrable_of_continuousOn hM hg.continuous.continuousOn).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add hfI (hgI.const_mul t),integral_const_mul]
  unfold centeredSurfacePair
  ring

private theorem sq_pair_le_of_nonneg_quadratic {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ a + 2*t*b + t^2*c) : b^2 ≤ a*c := by
  by_cases hp : 0 < c
  · have hh := h (-b/c)
    have he : a + 2*(-b/c)*b + (-b/c)^2*c = (a*c-b^2)/c := by field_simp; ring
    rw [he] at hh
    exact sub_nonneg.mp ((div_nonneg_iff.mp hh).resolve_right (fun hh => hp.not_ge hh.2) |>.1)
  · have hc₀ : c=0 := le_antisymm (le_of_not_gt hp) hc
    by_cases hb : b=0
    · simp [hb,hc₀]
    · have hh := h (-(a+1)/(2*b))
      rw [hc₀,mul_zero,add_zero] at hh
      have he : a + 2 * (-(a+1)/(2*b))*b = -1 := by field_simp; ring
      rw [he] at hh
      linarith

/-- Cauchy–Schwarz for the semidefinite form, including its nullspace. -/
theorem centeredSurfacePair_sq_le (hM : Hypersurface M) (hn : 0 < n)
    {f g : E (n+2) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (centeredSurfacePair M f g)^2 ≤
      centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) f *
      centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) g := by
  rw [← centeredSurfacePair_self hM f,← centeredSurfacePair_self hM g]
  apply sq_pair_le_of_nonneg_quadratic
  · rw [centeredSurfacePair_self hM]
    exact centeredIntrinsicDefect_areaProbability_nonneg hM hn hf
  · rw [centeredSurfacePair_self hM]
    exact centeredIntrinsicDefect_areaProbability_nonneg hM hn hg
  · intro t
    rw [← centeredSurfacePair_quadratic hM hf hg t]
    exact centeredIntrinsicDefect_areaProbability_nonneg hM hn (hf.add (contDiff_const.mul hg))

end YauGap.Normalization
