module

public import YauGap.Resolvent.Operator
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public noncomputable section

open scoped InnerProductSpace Topology
open MeasureTheory Set

namespace YauGap.Resolvent

variable {n : ℕ} {M : Set (E (n + 2))}

/-- The resolvent eigenspace at a specified real value. -/
abbrev eigenspace (hM : Hypersurface M) (ρ : ℝ) : Submodule ℝ (scalarClosure hM) :=
  Module.End.eigenspace (R hM).toLinearMap ρ

theorem eigenspace_zero_eq_bot (hM : Hypersurface M) : eigenspace hM 0 = ⊥ := by
  rw [eigenspace, Module.End.eigenspace_zero]
  exact LinearMap.ker_eq_bot.mpr (injective_R hM)

instance eigenspace_finiteDimensional (hM : Hypersurface M) (ρ : ℝ) :
    FiniteDimensional ℝ (eigenspace hM ρ) := by
  by_cases h : ρ = 0
  · subst ρ
    rw [eigenspace_zero_eq_bot]
    infer_instance
  · exact ContinuousLinearMap.finite_dimensional_eigenspace (isCompactOperator_R hM) ρ h

theorem isSymmetric_R (hM : Hypersurface M) : (R hM).IsSymmetric :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mp (isSelfAdjoint_R hM)

set_option maxHeartbeats 900000 in
theorem iSup_eigenspaces_orthogonal_eq_bot (hM : Hypersurface M) :
    (⨆ ρ, eigenspace hM ρ)ᗮ = ⊥ :=
  ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot (isCompactOperator_R hM)
    (isSymmetric_R hM)

theorem iSup_eigenspaces_dense (hM : Hypersurface M) :
    (⨆ ρ, eigenspace hM ρ).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, iSup_eigenspaces_orthogonal_eq_bot,
    Submodule.bot_orthogonal_eq_top]

/-- The spectral index retains each eigenvalue and an index within its finite-dimensional
eigenspace. The fiber over zero has no elements. -/
abbrev SpectralIndex (hM : Hypersurface M) :=
  Σ ρ : ℝ, Fin (Module.finrank ℝ (eigenspace hM ρ))

/-- A choice of orthonormal coordinates in each finite-dimensional eigenspace. -/
def eigenBasisAt (hM : Hypersurface M) (ρ : ℝ) :
    OrthonormalBasis (Fin (Module.finrank ℝ (eigenspace hM ρ))) ℝ (eigenspace hM ρ) :=
  stdOrthonormalBasis ℝ (eigenspace hM ρ)

/-- The family of eigenvectors obtained from the eigenspace bases. -/
def spectralVector (hM : Hypersurface M) (i : SpectralIndex hM) : scalarClosure hM :=
  (eigenBasisAt hM i.1 i.2).val

set_option maxHeartbeats 900000 in
theorem orthonormal_spectralVector (hM : Hypersurface M) :
    Orthonormal ℝ (spectralVector hM) :=
  (isSymmetric_R hM).orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
    (fun ρ => (eigenBasisAt hM ρ).orthonormal)

theorem eigenspace_le_span_spectralVector (hM : Hypersurface M) (ρ : ℝ) :
    eigenspace hM ρ ≤ Submodule.span ℝ (range (spectralVector hM)) := by
  let K := eigenspace hM ρ
  have h := (eigenBasisAt hM ρ).toBasis.span_eq
  have hmap : Submodule.map K.subtype (Submodule.span ℝ (range (eigenBasisAt hM ρ))) = K := by
    rw [show Submodule.span ℝ (range (eigenBasisAt hM ρ)) = ⊤ from h,
      Submodule.map_top, Submodule.range_subtype]
  change K ≤ _
  rw [← hmap, Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact ⟨⟨ρ, i⟩, rfl⟩

theorem spectralVector_span_orthogonal_eq_bot (hM : Hypersurface M) :
    (Submodule.span ℝ (range (spectralVector hM)))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  exact (Submodule.orthogonal_le (iSup_le (eigenspace_le_span_spectralVector hM))).trans
    (le_of_eq (iSup_eigenspaces_orthogonal_eq_bot hM))

/-- A complete Hilbert basis of resolvent eigenvectors in the closed scalar subspace. -/
def spectralBasis (hM : Hypersurface M) :
    HilbertBasis (SpectralIndex hM) ℝ (scalarClosure hM) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_spectralVector hM)
    (spectralVector_span_orthogonal_eq_bot hM)

theorem spectralBasis_apply (hM : Hypersurface M) (i : SpectralIndex hM) :
    spectralBasis hM i = spectralVector hM i :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_spectralVector hM)
    (spectralVector_span_orthogonal_eq_bot hM)) i

theorem R_spectralBasis (hM : Hypersurface M) (i : SpectralIndex hM) :
    R hM (spectralBasis hM i) = i.1 • spectralBasis hM i := by
  rw [spectralBasis_apply]
  exact Module.End.mem_eigenspace_iff.mp (eigenBasisAt hM i.1 i.2).property

theorem spectralValue_pos (hM : Hypersurface M) (i : SpectralIndex hM) : 0 < i.1 :=
  eigenvalue_R_pos hM ((spectralBasis hM).orthonormal.ne_zero i) (R_spectralBasis hM i)

theorem spectralValue_le_one (hM : Hypersurface M) (i : SpectralIndex hM) : i.1 ≤ 1 :=
  eigenvalue_R_le_one hM ((spectralBasis hM).orthonormal.ne_zero i) (R_spectralBasis hM i)

/-- The compact resolvent acts by multiplying each Hilbert basis coefficient by its eigenvalue. -/
theorem hasSum_resolvent_spectral (hM : Hypersurface M) (x : scalarClosure hM) :
    HasSum (fun i : SpectralIndex hM =>
      ((spectralBasis hM).repr x i * i.1) • spectralBasis hM i) (R hM x) := by
  have h := (R hM).hasSum ((spectralBasis hM).hasSum_repr x)
  simpa only [Function.comp_apply, map_smul, R_spectralBasis, smul_smul] using h

/-- Each Hilbert basis vector is the scalar component of a graph weak eigenvector. -/
theorem exists_weakEigenvector_of_spectralBasis (hM : Hypersurface M) (i : SpectralIndex hM) :
    ∃ p : graphClosure hM, J hM p = spectralBasis hM i ∧ IsWeakEigenvector hM (i.1⁻¹ - 1) p :=
  exists_weakEigenvector_of_R hM ((spectralBasis hM).orthonormal.ne_zero i) (R_spectralBasis hM i)

end YauGap.Resolvent
