module

public import YauGap.Limit.PoissonLoad
public import YauGap.Harmonic.TraceGlobal

@[expose] public noncomputable section

open scoped ContDiff ENNReal InnerProductSpace MeasureTheory
open MeasureTheory Set

namespace YauGap.Limit

open Harmonic

variable {n : ℕ} {M : Set (E (n + 2))}

/-- The real hypersurface trace estimate in the Hilbert norm of spherical jets. -/
theorem surfaceMass_le_sphereJet (hM : Hypersurface M) :
    ∃ C : ℝ, ∀ f : E (n + 2) → ℝ, ∀ hf : ContDiff ℝ ∞ f,
      surfaceMass M f ≤ C * ‖sideJetL2 (unitSphere n) f hf‖ ^ 2 := by
  obtain ⟨C, hC, htrace⟩ := surface_trace_interpolation hM 1 one_pos
  refine ⟨max C 1, fun f hf => ?_⟩
  rw [sideJetL2_norm_sq, sideMeasure_unitSphere, mul_add]
  exact (htrace f hf).trans
    (add_le_add (mul_le_mul_of_nonneg_right (le_max_left C 1) (integral_nonneg fun _ => sq_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right C 1) (integral_nonneg fun _ => sq_nonneg _)))

theorem sphereJetTrace_centered_of_hypersurface (hM : Hypersurface M)
    (f : CenteredSphereTests n) :
    sphereJetTrace hM (centeredSphereJetIn n f) = centeredSurfaceRestriction hM f :=
  sphereJetTrace_centered hM (surfaceMass_le_sphereJet hM) f

/-- Existence and uniqueness of the mean-zero spherical Poisson potential for an
arbitrary square-integrable charge on the actual interface. -/
theorem exists_unique_spherePoissonJet (hM : Hypersurface M) (G : Lp ℝ 2 (surfaceMeasure M)) :
    ∃! p : sphereMeanZeroSpace n, IsSpherePoissonJet G p :=
  ⟨spherePoissonJet hM G, spherePoissonJet_weak hM (surfaceMass_le_sphereJet hM) G,
    fun _ hp => spherePoissonJet_unique hM (surfaceMass_le_sphereJet hM) hp⟩

theorem spherePoissonJet_weak_of_hypersurface (hM : Hypersurface M)
    (G : Lp ℝ 2 (surfaceMeasure M)) : IsSpherePoissonJet G (spherePoissonJet hM G) :=
  spherePoissonJet_weak hM (surfaceMass_le_sphereJet hM) G

/-- Passing from Hausdorff area to a constant multiple of area and dividing the potential
by its normalization rescales both terms of the Poisson equation by the same factor. -/
theorem spherePoissonJet_weak_scaled (hM : Hypersurface M)
    (G : Lp ℝ 2 (surfaceMeasure M)) {κ σ : ℝ} (hκ : 0 ≤ κ)
    {φ : E (n + 2) → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (let p := spherePoissonJet hM ((κ / σ) • G)
     ∫ x, ⟪sideGradientL2 (unitSphere n) p.val x, Geometry.roundGradient φ x⟫_ℝ
       ∂sphereVolume n) =
      σ⁻¹ * (∫ x, G x * φ x ∂(ENNReal.ofReal κ • surfaceMeasure M)) -
      (σ⁻¹ * (∫ x, G x ∂(ENNReal.ofReal κ • surfaceMeasure M)) / (sphereVolume n).real univ) *
        (∫ x, φ x ∂sphereVolume n) := by
  have h := spherePoissonJet_weak_of_hypersurface hM ((κ / σ) • G) φ hφ
  have hG := Lp.coeFn_smul (κ / σ) G
  have hGφ : (∫ x, ((κ / σ) • G) x * φ x ∂surfaceMeasure M) =
      (κ / σ) * ∫ x, G x * φ x ∂surfaceMeasure M := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hG] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hG₀ : (∫ x, ((κ / σ) • G) x ∂surfaceMeasure M) =
      (κ / σ) * ∫ x, G x ∂surfaceMeasure M := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hG.mono fun x hx => by simpa only [Pi.smul_apply, smul_eq_mul] using hx)
  dsimp only
  rw [h, hGφ, spherePoissonCompensation, hG₀, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hκ, smul_eq_mul, smul_eq_mul]
  ring

end YauGap.Limit
