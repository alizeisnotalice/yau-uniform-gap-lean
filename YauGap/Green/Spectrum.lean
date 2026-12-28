module

public import YauGap.Green.Extension
public import YauGap.Green.Identity
public import YauGap.Geometry.Compatibility

/-! # Positive classical eigenvalues and the Rayleigh quotient -/

@[expose] public noncomputable section

namespace YauGap.Green

open MeasureTheory Geometry Filter Function Set
open scoped Topology ContDiff InnerProductSpace

variable {n : ℕ} {M : Set (E (n+2))} {a : ℝ} {f : E (n+2) → ℝ}

/-- Every eigenfunction from the intrinsic definition has an ambient smooth
representative satisfying the same pointwise equation in every patch. -/
theorem eigenfunction_of_mem (hM : Hypersurface M) (ha : a ∈ positiveSpectrum M) :
    ∃ F : E (n+2) → ℝ, ContDiff ℝ ∞ F ∧ (∃ x ∈ M, F x ≠ 0) ∧
      IsLaplacian M F (fun x => -(a * F x)) := by
  obtain ⟨_, f, ⟨x, hx, hfx⟩, he⟩ := ha
  have hf : SmoothAlong M f := fun U X h => (he U X h).1
  obtain ⟨F, hF, hEq⟩ := exists_extension hM hf
  refine ⟨F, hF, ⟨x, hx, (hEq hx).trans_ne hfx⟩, ?_⟩
  intro U X h u hu
  have hc : F ∘ X =ᶠ[𝓝 u] f ∘ X := by
    filter_upwards [h.1.mem_nhds hu] with y hy
    exact hEq (Area.patch_image_subset h (Subset.refl U) (mem_image_of_mem X hy))
  obtain ⟨v, hv, hvf⟩ := (he U X h).2 u hu
  have hv' : v = tangentCoordinate X u (contract X u X) :=
    h.2.2.1 u hu (hv.trans (fderiv_tangentCoordinate X u _).symm)
  subst v
  change localLaplacian X (F ∘ X) u = -(a * F (X u))
  rw [localLaplacian_congr hc, show F (X u) = f (X u) from hc.eq_of_nhds]
  exact (neg_neg _).symm.trans (congrArg Neg.neg hvf)

theorem mem_of_eigenfunction (ha : 0 < a) (hf : ContDiff ℝ ∞ f)
    (hne : ∃ x ∈ M, f x ≠ 0) (hΔ : IsLaplacian M f (fun x => -(a * f x))) :
    a ∈ positiveSpectrum M := by
  refine ⟨ha, f, hne, fun U X h => ⟨hf.comp_contDiffOn h.2.1, fun u hu => ?_⟩⟩
  refine ⟨tangentCoordinate X u (contract X u X), fderiv_tangentCoordinate X u _, ?_⟩
  change -localLaplacian X (f ∘ X) u = _
  rw [hΔ U X h u hu, neg_neg]

/-- The variational equation includes constants and hence tests the mean. -/
theorem weak_of_eigenfunction (hM : Hypersurface M) (hf : ContDiff ℝ ∞ f)
    (hΔ : IsLaplacian M f (fun x => -(a * f x)))
    (g : E (n+2) → ℝ) (hg : ContDiff ℝ ∞ g) :
    dirichletForm M f g = a * surfaceInner M f g := by
  rw [green_first hM hf (continuous_const.mul hf.continuous |>.neg |>.continuousOn) hΔ hg]
  change -(∫ x, g x * -(a * f x) ∂surfaceMeasure M) = _
  rw [← integral_neg, surfaceInner, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by change -(g x * -(a * f x)) = a * (f x * g x); ring)

theorem mean_zero_of_weak (ha : a ≠ 0)
    (hw : ∀ g, ContDiff ℝ ∞ g → dirichletForm M f g = a * surfaceInner M f g) :
    (∫ x, f x ∂surfaceMeasure M) = 0 := by
  have h := hw (fun _ => 1) contDiff_const
  simpa [dirichletForm, surfaceGradient, gradient, surfaceInner, ha] using h.symm

theorem rayleigh_of_mem (hM : Hypersurface M) (ha : a ∈ positiveSpectrum M) :
    ∃ F, RayleighTest M F ∧ rayleighQuotient M F = a ∧
      ∀ g, ContDiff ℝ ∞ g → dirichletForm M F g = a * surfaceInner M F g := by
  obtain ⟨F, hF, ⟨x, hx, hFx⟩, hΔ⟩ := eigenfunction_of_mem hM ha
  have hm := surfaceMass_pos hM hF.continuous hx hFx
  have hweak := weak_of_eigenfunction hM hF hΔ
  refine ⟨F, ⟨hF, mean_zero_of_weak ha.1.ne' hweak, hm⟩, ?_, hweak⟩
  rw [rayleighQuotient, ← dirichletForm_self, hweak F hF, surfaceInner_self,
    mul_div_cancel_right₀ _ hm.ne']

theorem firstRayleighValue_le_of_mem (hM : Hypersurface M) (ha : a ∈ positiveSpectrum M) :
    firstRayleighValue M ≤ a := by
  obtain ⟨_, hF, rfl, _⟩ := rayleigh_of_mem hM ha
  exact firstRayleighValue_le hF

theorem firstRayleighValue_le_dimension (hM : Hypersurface M) (hn : 0 < n) :
    firstRayleighValue M ≤ n :=
  firstRayleighValue_le_of_mem hM (dimension_mem_positiveSpectrum hn hM)

end YauGap.Green
