module

public import YauGap.Regularity.Coefficients
public import YauGap.Poincare.Surface

/-! # From coordinate jets to the surface energy pairing -/

@[expose] public noncomputable section

namespace YauGap.Regularity

open MeasureTheory Filter Function Set Geometry Green
open scoped ContDiff Topology InnerProductSpace Matrix

variable {n : ℕ} {M : Set (E (n+2))} {U K : Set (E n)} {X : E n → E (n+2)}
  {f g : E (n+2) → ℝ}

/-- The integrand for the shifted weak equation. -/
def surfacePairing (M : Set (E (n+2))) (a : ℝ) (f g : E (n+2) → ℝ)
    (x : E (n+2)) : ℝ :=
  ⟪surfaceGradient M f x, surfaceGradient M g x⟫_ℝ - a * f x * g x

theorem jetPairing_comp (h : Patch M U X) {u : E n} (hu : u ∈ U) (a : ℝ)
    (hf : DifferentiableAt ℝ f (X u)) (hg : DifferentiableAt ℝ g (X u)) :
    jetPairing X a u (jet (f ∘ X) u) (jet (g ∘ X) u) =
      Area.jacobian X u * surfacePairing M a f g (X u) := by
  rw [surfacePairing, ← derivative_gradCoeffs h hu hf hg]
  simp only [jetPairing, valueSlot_jet, derivativeSlot_jet, leading, zeroth, gradCoeffs,
    map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_sub,
    Finset.mul_sum]
  apply congrArg₂ (· - ·)
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · simp only [comp_apply]
    ring

theorem integrable_surfacePairing (hM : Hypersurface M) (a : ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Integrable (surfacePairing M a f g) (surfaceMeasure M) :=
  (integrable_surfaceGradient_inner hM (hf.of_le (by simp)) (hg.of_le (by simp))).sub
    (surface_integrable_of_continuousOn hM
      ((continuous_const.mul hf.continuous).mul hg.continuous).continuousOn)

theorem integral_surfacePairing (hM : Hypersurface M) (a : ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (∫ x, surfacePairing M a f g x ∂surfaceMeasure M) =
      dirichletForm M f g - a * surfaceInner M f g := by
  have hi : Integrable (fun x => a * f x * g x) (surfaceMeasure M) :=
    surface_integrable_of_continuousOn hM
      ((continuous_const.mul hf.continuous).mul hg.continuous).continuousOn
  unfold surfacePairing
  rw [integral_sub (integrable_surfaceGradient_inner hM (hf.of_le (by simp))
    (hg.of_le (by simp))) hi]
  simp only [dirichletForm, surfaceInner, mul_assoc, integral_const_mul]

theorem smooth_comp_chart (h : Patch M U X) (hk : K ⊆ U) (hf : ContDiff ℝ ∞ f) :
    ∀ x ∈ K, ContDiffAt ℝ ∞ (f ∘ X) x :=
  fun _ hx => (hf.comp_contDiffOn h.2.1).contDiffAt (h.1.mem_nhds (hk hx))

variable [CompactSpace K]

theorem helmholtz_pullback (hM : Hypersurface M) (h : Patch M U X)
    (hk : K ⊆ U) (a : ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    helmholtz K X a (jetL2 K (f ∘ X)) (jetL2 K (g ∘ X)) =
      ∫ x in X '' K, surfacePairing M a f g x ∂surfaceMeasure M := by
  have hc : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  rw [helmholtz_jetL2 h hk a (smooth_comp_chart h hk hf) (smooth_comp_chart h hk hg),
    Area.integral_surface_chart h hc.measurableSet hk
      (integrable_surfacePairing hM a hf hg).aestronglyMeasurable.restrict]
  exact setIntegral_congr_fun hc.measurableSet fun x hx =>
    jetPairing_comp h (hk hx) a (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)

/-- The localized test has no contribution outside the image of K. -/
theorem helmholtz_pullback_test (hM : Hypersurface M) (h : Patch M U X)
    (hk : K ⊆ U) (a : ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {φ : E n → ℝ} (he : EqOn (g ∘ X) φ U)
    (hs : ∀ x ∈ M, x ∉ X '' K → g x = 0 ∧ surfaceGradient M g x = 0) :
    helmholtz K X a (jetL2 K (f ∘ X)) (jetL2 K φ) =
      dirichletForm M f g - a * surfaceInner M f g := by
  have hp (x) (hx : x ∈ K) : (g ∘ X) =ᶠ[𝓝 x] φ := he.eventuallyEq_of_mem (h.1.mem_nhds (hk hx))
  have hφ : ∀ x ∈ K, ContDiffAt ℝ ∞ φ x :=
    fun x hx => (smooth_comp_chart h hk hg x hx).congr_of_eventuallyEq (hp x hx).symm
  have hj : jetL2 K (g ∘ X) = jetL2 K φ := by
    apply Lp.ext
    filter_upwards [jetL2_ae (smooth_comp_chart h hk hg), jetL2_ae hφ] with x h₁ h₂
    rw [h₁, h₂, jet, jet, (hp x x.property).gradient_eq, (hp x x.property).eq_of_nhds]
  rw [← hj, helmholtz_pullback hM h hk a hf hg, ← integral_surfacePairing hM a hf hg]
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  have hm : ∀ᵐ x ∂surfaceMeasure M, x ∈ M := ae_restrict_mem hM.1.measurableSet
  filter_upwards [hm] with x hx hout
  simp only [surfacePairing, (hs x hx hout).1, (hs x hx hout).2, inner_zero_right,
    mul_zero, sub_zero]

end YauGap.Regularity
