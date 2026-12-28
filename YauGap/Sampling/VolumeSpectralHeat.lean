module

public import YauGap.Resolvent.FullL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public noncomputable section

namespace YauGap.Sampling

open YauGap.Resolvent
open scoped InnerProductSpace NNReal

theorem norm_volumeMultiplier_term_le {a b : ℝ} (ha : |a| ≤ 1) : ‖a * b‖ ≤ ‖b‖ := by
  rw [norm_mul, Real.norm_eq_abs a]
  exact mul_le_of_le_one_left (norm_nonneg b) ha

/-- Multiplication by uniformly bounded real coefficients is a contraction
on the square-summable representation of a Hilbert space. -/
def volumeHeatMultiplier {ι : Type*} (a : ι → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    lp (fun _ : ι => ℝ) 2 →L[ℝ] lp (fun _ : ι => ℝ) 2 := by
  let F (u : lp (fun _ : ι => ℝ) 2) : lp (fun _ : ι => ℝ) 2 :=
    ⟨fun i => a i * u i, u.memℓp.mono' (fun i => norm_volumeMultiplier_term_le (ha i))⟩
  let L : lp (fun _ : ι => ℝ) 2 →ₗ[ℝ] lp (fun _ : ι => ℝ) 2 :=
    { toFun := F
      map_add' := by
        intro u v
        apply lp.ext
        funext i
        change a i * (u i + v i) = a i * u i + a i * v i
        exact mul_add _ _ _
      map_smul' := by
        intro c u
        apply lp.ext
        funext i
        change a i * (c * u i) = c * (a i * u i)
        exact mul_left_comm _ _ _ }
  exact L.mkContinuous 1 (fun u => by
    rw [one_mul]
    exact lp.norm_mono (by norm_num) (fun i => norm_volumeMultiplier_term_le (ha i)))

@[simp]
theorem volumeHeatMultiplier_apply {ι : Type*} (a : ι → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (u : lp (fun _ : ι => ℝ) 2) (i : ι) : volumeHeatMultiplier a ha u i = a i * u i := rfl

variable {n : ℕ} {M : Set (E (n + 2))}

theorem volumeHeatMode_nonneg (hM : Hypersurface M) (i : SpectralIndex hM) :
    0 ≤ i.1⁻¹ - 1 := by
  obtain ⟨p, _, hp⟩ := exists_weakEigenvector_of_fullSpectralBasis hM i
  exact hp.nonneg hM

/-- Spectral heat on full surface \(L^2\) at a nonnegative time. Its
spectrum is that of the actual graph resolvent. -/
def volumeSurfaceSpectralHeat (hM : Hypersurface M) (t : ℝ≥0) :
    ScalarL2 M →L[ℝ] ScalarL2 M :=
  let e := fullSpectralBasis hM
  let a (i : SpectralIndex hM) := Real.exp (-((t : ℝ) * (i.1⁻¹ - 1)))
  let P := volumeHeatMultiplier a (fun i => by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg t.coe_nonneg (volumeHeatMode_nonneg hM i)))
  e.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (P.comp e.repr.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp]
theorem volumeSurfaceSpectralHeat_repr (hM : Hypersurface M) (t : ℝ≥0) (u : ScalarL2 M)
    (i : SpectralIndex hM) :
    (fullSpectralBasis hM).repr (volumeSurfaceSpectralHeat hM t u) i =
      Real.exp (-((t : ℝ) * (i.1⁻¹ - 1))) * (fullSpectralBasis hM).repr u i := by
  simp only [volumeSurfaceSpectralHeat, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply, volumeHeatMultiplier_apply]

theorem volumeSurfaceSpectralHeat_norm_apply_le (hM : Hypersurface M) (t : ℝ≥0)
    (u : ScalarL2 M) : ‖volumeSurfaceSpectralHeat hM t u‖ ≤ ‖u‖ := by
  let e := fullSpectralBasis hM
  rw [← e.repr.norm_map (volumeSurfaceSpectralHeat hM t u), ← e.repr.norm_map u]
  apply lp.norm_mono (by norm_num)
  intro i
  rw [volumeSurfaceSpectralHeat_repr]
  apply norm_volumeMultiplier_term_le
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg t.coe_nonneg (volumeHeatMode_nonneg hM i))

@[simp]
theorem volumeSurfaceSpectralHeat_zero (hM : Hypersurface M) (u : ScalarL2 M) :
    volumeSurfaceSpectralHeat hM 0 u = u := by
  apply (fullSpectralBasis hM).repr.injective
  apply lp.ext
  funext i
  simp

theorem volumeSurfaceSpectralHeat_add (hM : Hypersurface M) (s t : ℝ≥0) (u : ScalarL2 M) :
    volumeSurfaceSpectralHeat hM (s + t) u =
      volumeSurfaceSpectralHeat hM s (volumeSurfaceSpectralHeat hM t u) := by
  apply (fullSpectralBasis hM).repr.injective
  apply lp.ext
  funext i
  simp only [volumeSurfaceSpectralHeat_repr, NNReal.coe_add, add_mul, neg_add,
    Real.exp_add, mul_assoc]

theorem volumeSurfaceSpectralHeat_basis (hM : Hypersurface M) (t : ℝ≥0) (i : SpectralIndex hM) :
    volumeSurfaceSpectralHeat hM t (fullSpectralBasis hM i) =
      Real.exp (-((t : ℝ) * (i.1⁻¹ - 1))) • fullSpectralBasis hM i := by
  classical
  let e := fullSpectralBasis hM
  apply e.repr.injective
  apply lp.ext
  funext j
  change e.repr (volumeSurfaceSpectralHeat hM t (e i)) j = e.repr (_ • e i) j
  rw [volumeSurfaceSpectralHeat_repr, map_smul, e.repr_self]
  by_cases h : j = i
  · subst j
    simp
  · simp [lp.single_apply, Pi.single_apply, h]

theorem volumeSurfaceSpectralHeat_inner (hM : Hypersurface M) (t : ℝ≥0) (u v : ScalarL2 M) :
    ⟪volumeSurfaceSpectralHeat hM t u, v⟫_ℝ = ⟪u, volumeSurfaceSpectralHeat hM t v⟫_ℝ := by
  let e := fullSpectralBasis hM
  rw [← (e.hasSum_inner_mul_inner (volumeSurfaceSpectralHeat hM t u) v).tsum_eq,
    ← (e.hasSum_inner_mul_inner u (volumeSurfaceSpectralHeat hM t v)).tsum_eq]
  apply tsum_congr
  intro i
  rw [real_inner_comm (e i) (volumeSurfaceSpectralHeat hM t u), real_inner_comm (e i) u]
  simp only [← e.repr_apply_apply, e, volumeSurfaceSpectralHeat_repr]
  ring

end YauGap.Sampling
