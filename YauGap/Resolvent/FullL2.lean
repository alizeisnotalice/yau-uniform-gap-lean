module

public import YauGap.Resolvent.Spectrum
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter MeasureTheory Set

namespace YauGap.Resolvent

variable {n : ℕ} {M : Set (E (n + 2))}

/-- Schwartz restrictions are already enough to exhaust the scalar (L^2) closure. -/
theorem scalarClosure_eq_top (hM : Hypersurface M) : scalarClosure hM = ⊤ := by
  let μ := surfaceMeasure M
  let : IsFiniteMeasure μ := surfaceMeasure_finite hM.1 hM.2.2.2.1
  let F : SchwartzMap (E (n + 2)) ℝ →L[ℝ] ScalarL2 M := SchwartzMap.toLpCLM ℝ ℝ 2 μ
  have hF : DenseRange F :=
    SchwartzMap.denseRange_toLpCLM (μ := μ) (by simp : (2 : ENNReal) ≠ ⊤)
  have hs : Set.range F ⊆ ((smoothGraph hM).map (fstL M).toLinearMap : Set (ScalarL2 M)) := by
    rintro _ ⟨f, rfl⟩
    have hf : ContDiff ℝ ∞ (f : E (n + 2) → ℝ) := f.smooth ⊤
    have hEq : surfaceL2 hM f hf.continuous = F f := by
      apply Lp.ext
      exact (surfaceL2_ae hM f hf.continuous).trans
        (f.coeFn_toLp (p := 2) (by simp) μ).symm
    exact ⟨smoothPair hM f hf, ⟨f, hf, rfl⟩, hEq⟩
  apply top_unique
  intro x _
  exact closure_mono hs (hF x)

/-- The scalar closure is canonically isometric to the full scalar surface (L^2) space. -/
def scalarClosureEquiv (hM : Hypersurface M) : scalarClosure hM ≃ₗᵢ[ℝ] ScalarL2 M :=
  LinearIsometryEquiv.ofSurjective (scalarClosure hM).subtypeₗᵢ fun x =>
    ⟨⟨x, by rw [scalarClosure_eq_top]; exact Submodule.mem_top⟩, rfl⟩

@[simp]
theorem scalarClosureEquiv_apply (hM : Hypersurface M) (x : scalarClosure hM) :
    scalarClosureEquiv hM x = x.val := rfl

theorem Jambient_eq_comp (hM : Hypersurface M) :
    Jambient hM = ((scalarClosureEquiv hM) : scalarClosure hM →L[ℝ] ScalarL2 M).comp (J hM) := by
  ext p
  rfl

/-- The compact resolvent (J J^*) on the full scalar surface (L^2) space. -/
def Rambient (hM : Hypersurface M) : ScalarL2 M →L[ℝ] ScalarL2 M :=
  (Jambient hM).comp (Jambient hM).adjoint

theorem isCompactOperator_Rambient (hM : Hypersurface M) :
    IsCompactOperator (Rambient hM) :=
  (isCompactOperator_Jambient hM).comp_clm (Jambient hM).adjoint

theorem isSelfAdjoint_Rambient (hM : Hypersurface M) : IsSelfAdjoint (Rambient hM) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', Rambient, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

theorem Rambient_intertwine (hM : Hypersurface M) (x : scalarClosure hM) :
    Rambient hM (scalarClosureEquiv hM x) = scalarClosureEquiv hM (R hM x) := by
  rw [Rambient, Jambient_eq_comp, ContinuousLinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_eq_symm]
  change scalarClosureEquiv hM (J hM ((J hM).adjoint
    ((scalarClosureEquiv hM).symm (scalarClosureEquiv hM x)))) =
      scalarClosureEquiv hM (J hM ((J hM).adjoint x))
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem injective_Rambient (hM : Hypersurface M) : Function.Injective (Rambient hM) := by
  intro x y h
  obtain ⟨x', rfl⟩ := (scalarClosureEquiv hM).surjective x
  obtain ⟨y', rfl⟩ := (scalarClosureEquiv hM).surjective y
  rw [Rambient_intertwine, Rambient_intertwine] at h
  exact congrArg (scalarClosureEquiv hM) (injective_R hM ((scalarClosureEquiv hM).injective h))

theorem inner_Rambient_nonneg (hM : Hypersurface M) (x : ScalarL2 M) :
    0 ≤ ⟪x, Rambient hM x⟫_ℝ := by
  obtain ⟨y, rfl⟩ := (scalarClosureEquiv hM).surjective x
  rw [Rambient_intertwine, LinearIsometryEquiv.inner_map_map]
  exact inner_R_nonneg hM y

/-- A complete Hilbert basis of full surface (L^2) consisting of resolvent modes. -/
def fullSpectralBasis (hM : Hypersurface M) : HilbertBasis (SpectralIndex hM) ℝ (ScalarL2 M) :=
  HilbertBasis.ofRepr ((scalarClosureEquiv hM).symm.trans (spectralBasis hM).repr)

theorem fullSpectralBasis_apply (hM : Hypersurface M) (i : SpectralIndex hM) :
    fullSpectralBasis hM i = scalarClosureEquiv hM (spectralBasis hM i) :=
  rfl

theorem Rambient_fullSpectralBasis (hM : Hypersurface M) (i : SpectralIndex hM) :
    Rambient hM (fullSpectralBasis hM i) = i.1 • fullSpectralBasis hM i := by
  rw [fullSpectralBasis_apply, Rambient_intertwine, R_spectralBasis, map_smul]

theorem hasSum_Rambient_spectral (hM : Hypersurface M) (x : ScalarL2 M) :
    HasSum (fun i : SpectralIndex hM =>
      ((fullSpectralBasis hM).repr x i * i.1) • fullSpectralBasis hM i) (Rambient hM x) := by
  have h := (Rambient hM).hasSum ((fullSpectralBasis hM).hasSum_repr x)
  simpa only [Function.comp_apply, map_smul, Rambient_fullSpectralBasis, smul_smul] using h

theorem exists_weakEigenvector_of_fullSpectralBasis (hM : Hypersurface M) (i : SpectralIndex hM) :
    ∃ p : graphClosure hM, Jambient hM p = fullSpectralBasis hM i ∧
      IsWeakEigenvector hM (i.1⁻¹ - 1) p := by
  obtain ⟨p, hp, hh⟩ := exists_weakEigenvector_of_spectralBasis hM i
  exact ⟨p, congrArg (scalarClosureEquiv hM) hp, hh⟩

end YauGap.Resolvent
