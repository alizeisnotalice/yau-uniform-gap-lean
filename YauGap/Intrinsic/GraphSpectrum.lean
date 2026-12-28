module

public import YauGap.Resolvent.Classical
public import YauGap.Resolvent.Constants

/-! # The spectral norm and energy identities on the surface graph -/

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter MeasureTheory Set

namespace YauGap.Intrinsic

open Resolvent

variable {n : ℕ} {M : Set (E (n+2))} (hM : Hypersurface M)

/-- Scalar coefficient of a graph vector in the full surface spectral basis. -/
def graphCoefficient (p : graphClosure hM) (i : SpectralIndex hM) : ℝ :=
  ⟪fullSpectralBasis hM i, Jambient hM p⟫_ℝ

/-- The normalized adjoint images of the scalar modes give the graph basis. -/
def graphSpectralVector (i : SpectralIndex hM) : graphClosure hM :=
  (Real.sqrt i.1)⁻¹ • (Jambient hM).adjoint (fullSpectralBasis hM i)

theorem inner_graphSpectralVector (i : SpectralIndex hM) (p : graphClosure hM) :
    ⟪graphSpectralVector hM i, p⟫_ℝ =
      (Real.sqrt i.1)⁻¹ * graphCoefficient hM p i := by
  unfold graphSpectralVector
  exact (real_inner_smul_left ((Jambient hM).adjoint (fullSpectralBasis hM i)) p _).trans
    (congrArg (_ * ·) ((Jambient hM).adjoint_inner_left p (fullSpectralBasis hM i)))

theorem Jambient_graphSpectralVector (i : SpectralIndex hM) :
    Jambient hM (graphSpectralVector hM i) = Real.sqrt i.1 • fullSpectralBasis hM i := by
  have hp := spectralValue_pos hM i
  rw [graphSpectralVector, map_smul]
  change (Real.sqrt i.1)⁻¹ • Rambient hM (fullSpectralBasis hM i) = _
  rw [Rambient_fullSpectralBasis, smul_smul]
  congr 1
  calc
    (Real.sqrt i.1)⁻¹ * i.1 = (Real.sqrt i.1)⁻¹ * (Real.sqrt i.1)^2 := by
      rw [Real.sq_sqrt hp.le]
    _ = Real.sqrt i.1 := by
      rw [pow_two, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hp).ne', one_mul]

theorem orthonormal_graphSpectralVector : Orthonormal ℝ (graphSpectralVector hM) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_graphSpectralVector, graphCoefficient, Jambient_graphSpectralVector, real_inner_smul_right,
    orthonormal_iff_ite.mp (fullSpectralBasis hM).orthonormal]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, mul_one, inv_mul_cancel₀ (Real.sqrt_pos.mpr (spectralValue_pos hM i)).ne']
  · rw [if_neg hij, mul_zero, mul_zero]

theorem graphSpectralVector_orthogonal_eq_bot :
    (Submodule.span ℝ (range (graphSpectralVector hM)))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro p hp
  rw [Submodule.mem_bot]
  apply injective_Jambient hM
  apply (fullSpectralBasis hM).repr.injective
  ext i
  have hi : graphSpectralVector hM i ∈ Submodule.span ℝ (range (graphSpectralVector hM)) :=
    Submodule.subset_span (mem_range_self i)
  have he : ⟪graphSpectralVector hM i, p⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal hi hp
  rw [inner_graphSpectralVector] at he
  have hc := (mul_eq_zero.mp he).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr (spectralValue_pos hM i)).ne')
  simpa only [graphCoefficient, HilbertBasis.repr_apply_apply, map_zero, inner_zero_right, lp.coeFn_zero, Pi.zero_apply] using hc

def graphSpectralBasis : HilbertBasis (SpectralIndex hM) ℝ (graphClosure hM) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_graphSpectralVector hM)
    (graphSpectralVector_orthogonal_eq_bot hM)

theorem graphSpectralBasis_apply (i : SpectralIndex hM) :
    graphSpectralBasis hM i = graphSpectralVector hM i :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot (orthonormal_graphSpectralVector hM)
    (graphSpectralVector_orthogonal_eq_bot hM)) i

theorem hasSum_scalarMass (p : graphClosure hM) :
    HasSum (fun i => (graphCoefficient hM p i)^2) (‖Jambient hM p‖^2) := by
  simpa only [graphCoefficient, Real.norm_eq_abs, sq_abs] using
    (fullSpectralBasis hM).hasSum_norm_inner_sq (Jambient hM p)

theorem hasSum_graphNorm (p : graphClosure hM) :
    HasSum (fun i => (eigenvalue i+1) * (graphCoefficient hM p i)^2) (‖p‖^2) := by
  convert (graphSpectralBasis hM).hasSum_norm_inner_sq p using 1
  funext i
  symm
  rw [graphSpectralBasis_apply, inner_graphSpectralVector, Real.norm_eq_abs, sq_abs, mul_pow,
    inv_pow, Real.sq_sqrt (spectralValue_pos hM i).le, eigenvalue, sub_add_cancel]

theorem graph_norm_sq (p : graphClosure hM) :
    ‖p‖^2 = ‖Jambient hM p‖^2 + ‖p.val.snd‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 p.val

/-- The difference of Dirichlet energy and a scaled L² mass is its actual spectral sum. -/
theorem hasSum_graphDefect (p : graphClosure hM) (ℓ : ℝ) :
    HasSum (fun i => (eigenvalue i-ℓ) * (graphCoefficient hM p i)^2)
      (‖p.val.snd‖^2 - ℓ * ‖Jambient hM p‖^2) := by
  have hn := (hasSum_graphNorm hM p).sub ((hasSum_scalarMass hM p).mul_left (ℓ+1))
  have hval : ‖p‖ ^ 2 - (ℓ+1) * ‖Jambient hM p‖ ^ 2 =
      ‖p.val.snd‖^2 - ℓ * ‖Jambient hM p‖^2 := by
    rw [graph_norm_sq]
    ring
  rw [hval] at hn
  convert hn using 1
  funext i
  ring

theorem graphCoefficient_eq_zero_of_zero_mode (hn : 0 < n)
    {p : graphClosure hM} (hp : ⟪Jambient hM p, surfaceOneL2 hM⟫_ℝ = 0)
    {i : SpectralIndex hM} (hi : eigenvalue i = 0) : graphCoefficient hM p i = 0 := by
  obtain ⟨q,hq,hE⟩ := exists_weakEigenvector_of_fullSpectralBasis hM i
  change IsWeakEigenvector hM (eigenvalue i) q at hE
  have hzero := hE.2 q
  rw [hi, zero_mul] at hzero
  obtain ⟨c,hc⟩ := scalar_const_of_graph_gradient_zero hM hn (inner_self_eq_zero.mp hzero)
  have hc' : Jambient hM q = c • surfaceOneL2 hM :=
    congrArg (fun x : scalarClosure hM => x.val) hc
  rw [graphCoefficient, ← hq, hc', real_inner_smul_left, real_inner_comm, hp, mul_zero]

end YauGap.Intrinsic
