module

public import YauGap.Sampling.VolumeMinimalChord
public import YauGap.Sampling.VolumeSpectralHeat
public import YauGap.Resolvent.Closability
public import YauGap.Resolvent.Constants

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory YauGap.Resolvent
open scoped ContDiff InnerProductSpace NNReal

variable {n : ℕ} {M : Set (E (n + 2))}

/-- The heat action on an arbitrary eigenvector of the resolvent,
including a zero function or a vector in a repeated eigenspace. -/
theorem volumeSurfaceSpectralHeat_resolventEigen (hM : Hypersurface M) (t : ℝ≥0)
    (u : ScalarL2 M) (ρ : ℝ) (hρ : Rambient hM u = ρ • u) :
    volumeSurfaceSpectralHeat hM t u = Real.exp (-((t : ℝ) * (ρ⁻¹ - 1))) • u := by
  let e := fullSpectralBasis hM
  apply e.repr.injective
  apply lp.ext
  funext i
  change e.repr (volumeSurfaceSpectralHeat hM t u) i = e.repr (_ • u) i
  rw [volumeSurfaceSpectralHeat_repr, map_smul]
  change Real.exp (-((t : ℝ) * (i.1⁻¹ - 1))) * e.repr u i =
    Real.exp (-((t : ℝ) * (ρ⁻¹ - 1))) * e.repr u i
  by_cases hi : i.1 = ρ
  · rw [hi]
  · have h_cmp := (isSelfAdjoint_Rambient hM).isSymmetric (e i) u
    change ⟪Rambient hM (fullSpectralBasis hM i), u⟫_ℝ =
      ⟪fullSpectralBasis hM i, Rambient hM u⟫_ℝ at h_cmp
    rw [Rambient_fullSpectralBasis, hρ, real_inner_smul_left, real_inner_smul_right] at h_cmp
    have h_zero : (i.1 - ρ) * ⟪fullSpectralBasis hM i, u⟫_ℝ = 0 := by
      rw [sub_mul, h_cmp, sub_self]
    rw [e.repr_apply_apply, (mul_eq_zero.mp h_zero).resolve_left (sub_ne_zero.mpr hi), mul_zero, mul_zero]

/-- Intrinsic spectral heat fixes the actual constant function. -/
theorem volumeSurfaceSpectralHeat_one (hM : Hypersurface M) (t : ℝ≥0) :
    volumeSurfaceSpectralHeat hM t (surfaceOneL2 hM) = surfaceOneL2 hM := by
  have h₁ : Rambient hM (surfaceOneL2 hM) = (1 : ℝ) • surfaceOneL2 hM := by
    change Rambient hM (scalarClosureEquiv hM (scalarOne hM)) = (1 : ℝ) • _
    rw [Rambient_intertwine, R_scalarOne, one_smul]
    rfl
  simpa using volumeSurfaceSpectralHeat_resolventEigen hM t (surfaceOneL2 hM) 1 h₁

private theorem Rambient_volumeWeakEigen (hM : Hypersurface M) (p : graphClosure hM)
    (l : ℝ)
    (h : ∀ q : graphClosure hM, ⟪p.val.snd, q.val.snd⟫_ℝ = l * ⟪J hM p, J hM q⟫_ℝ) :
    Rambient hM (Jambient hM p) = (1 + l)⁻¹ • Jambient hM p := by
  rw [Jambient_eq_comp, ContinuousLinearMap.comp_apply]
  change Rambient hM (scalarClosureEquiv hM (J hM p)) = (1 + l)⁻¹ • (scalarClosureEquiv hM (J hM p))
  rw [Rambient_intertwine, ← map_smul]
  congr 1
  by_cases h_zero : J hM p = 0
  · simp [h_zero]
  · exact R_eigenvector_of_weak hM (show IsWeakEigenvector hM l p from ⟨h_zero, h⟩)

/-- The exact heat evolution of the centered squared chord distance.
It follows from the actual chart Laplacian and the graph Green identity. -/
theorem volumeSurfaceSpectralHeat_centeredChord (hM : Hypersurface M)
    (t : ℝ≥0) (p : E (n + 2)) (hp : ‖p‖ = 1) :
    ∃ hw : ContDiff ℝ ∞ (fun x => volumeSquaredChord p x - 2),
      volumeSurfaceSpectralHeat hM t (surfaceL2 hM (fun x => volumeSquaredChord p x - 2) hw.continuous) =
        Real.exp (-((t : ℝ) * (n : ℝ))) • surfaceL2 hM (fun x => volumeSquaredChord p x - 2) hw.continuous := by
  let w (x : E (n + 2)) := volumeSquaredChord p x - 2
  let L (x : E (n + 2)) := -(n : ℝ) * w x
  have hw : ContDiff ℝ ∞ w := (contDiff_volumeSquaredChord p).sub contDiff_const
  have hL : ContDiff ℝ ∞ L := contDiff_const.mul hw
  let W := smoothGraphVector hM w hw
  have h_lap : Green.IsLaplacian M w L := by
    intro U X hX u hu
    have h_form : w ∘ X = fun y => (-2 : ℝ) + (volumeSquaredChord p ∘ X) y := by
      funext y
      dsimp [w, Function.comp_def]
      ring
    rw [h_form, YauGap.Geometry.localLaplacian_const_add,
      isLaplacian_volumeSquaredChord hM p hp U X hX u hu]
    dsimp [L, w]
    ring
  have h_weak (q : graphClosure hM) :
      ⟪W.val.snd, q.val.snd⟫_ℝ = (n : ℝ) * ⟪J hM W, J hM q⟫_ℝ := by
    have h := graph_green hM q hw hL h_lap
    change ⟪q.val.snd, W.val.snd⟫_ℝ = -⟪Jambient hM q, surfaceL2 hM L hL.continuous⟫_ℝ at h
    have h_mul : surfaceL2 hM L hL.continuous = (-(n : ℝ)) • Jambient hM W :=
      surfaceL2_mul hM hw.continuous (-(n : ℝ))
    rw [h_mul, real_inner_smul_right] at h
    rw [real_inner_comm (q.val.snd) W.val.snd, h, real_inner_comm (J hM q) (J hM W)]
    change -(-(n : ℝ) * ⟪Jambient hM q, Jambient hM W⟫_ℝ) =
      (n : ℝ) * ⟪Jambient hM q, Jambient hM W⟫_ℝ
    ring
  have h := volumeSurfaceSpectralHeat_resolventEigen hM t (Jambient hM W) (1 + (n : ℝ))⁻¹
    (Rambient_volumeWeakEigen hM W n h_weak)
  refine ⟨hw, ?_⟩
  have h_JW : Jambient hM W = surfaceL2 hM w hw.continuous := rfl
  simpa only [h_JW, inv_inv, add_sub_cancel_left] using h

/-- The spectral heat moment of the uncentered squared chord distance
has the explicit Euclidean affine evolution. -/
theorem volumeSurfaceSpectralHeat_chord (hM : Hypersurface M)
    (t : ℝ≥0) (p : E (n + 2)) (hp : ‖p‖ = 1) :
    let Q := surfaceL2 hM (volumeSquaredChord p) (contDiff_volumeSquaredChord p).continuous
    let a := Real.exp (-((t : ℝ) * (n : ℝ)))
    volumeSurfaceSpectralHeat hM t Q = a • Q + (2 * (1 - a)) • surfaceOneL2 hM := by
  let Q := surfaceL2 hM (volumeSquaredChord p) (contDiff_volumeSquaredChord p).continuous
  let a := Real.exp (-((t : ℝ) * (n : ℝ)))
  obtain ⟨hw, hW⟩ := volumeSurfaceSpectralHeat_centeredChord hM t p hp
  have h_const : surfaceL2 hM (fun _ => 2) continuous_const = (2 : ℝ) • surfaceOneL2 hM := by
    change surfaceL2 hM (fun _ => 2) continuous_const =
      (2 : ℝ) • surfaceL2 hM (fun _ => 1) continuous_const
    simpa only [mul_one] using surfaceL2_mul hM (f := fun _ => 1) continuous_const 2
  have h_W : surfaceL2 hM (fun x => volumeSquaredChord p x - 2) hw.continuous =
      Q - (2 : ℝ) • surfaceOneL2 hM := by
    rw [← h_const]
    exact surfaceL2_sub hM (contDiff_volumeSquaredChord p).continuous continuous_const
  rw [h_W, map_sub, map_smul, volumeSurfaceSpectralHeat_one] at hW
  change volumeSurfaceSpectralHeat hM t Q = a • Q + (2 * (1 - a)) • surfaceOneL2 hM
  rw [sub_eq_iff_eq_add] at hW
  rw [hW, smul_sub, smul_smul]
  module

/-- The heat spread bound of the weighted-volume argument holds as an
almost-everywhere scalar estimate for the actual spectral operator. -/
theorem volumeSurfaceSpectralHeat_chord_moment_le (hM : Hypersurface M)
    (t : ℝ≥0) (p : E (n + 2)) (hp : ‖p‖ = 1) :
    let Q := surfaceL2 hM (volumeSquaredChord p) (contDiff_volumeSquaredChord p).continuous
    ∀ᵐ x ∂surfaceMeasure M, (volumeSurfaceSpectralHeat hM t Q) x ≤
      volumeSquaredChord p x + 2 * (n : ℝ) * (t : ℝ) := by
  let Q := surfaceL2 hM (volumeSquaredChord p) (contDiff_volumeSquaredChord p).continuous
  let a := Real.exp (-((t : ℝ) * (n : ℝ)))
  change ∀ᵐ x ∂surfaceMeasure M, (volumeSurfaceSpectralHeat hM t Q) x ≤ _
  rw [volumeSurfaceSpectralHeat_chord hM t p hp]
  have h_Q := surfaceL2_ae hM (volumeSquaredChord p) (contDiff_volumeSquaredChord p).continuous
  have h_one : (surfaceOneL2 hM : E (n + 2) → ℝ) =ᵐ[surfaceMeasure M] fun _ => 1 :=
    surfaceL2_ae hM (fun _ => 1) continuous_const
  filter_upwards [Lp.coeFn_add (a • Q) ((2 * (1 - a)) • surfaceOneL2 hM),
    Lp.coeFn_smul a Q, Lp.coeFn_smul (2 * (1 - a)) (surfaceOneL2 hM), h_Q, h_one] with
    x h_add h_a h_b h_q h_const
  rw [h_add, Pi.add_apply, h_a, h_b, Pi.smul_apply, Pi.smul_apply, h_q, h_const,
    smul_eq_mul, smul_eq_mul, mul_one]
  have h_exp₁ : a ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h_exp₂ : 1 - a ≤ (t : ℝ) * (n : ℝ) := by
    have h := Real.add_one_le_exp (-((t : ℝ) * (n : ℝ)))
    change -((t : ℝ) * (n : ℝ)) + 1 ≤ a at h
    linarith only [h]
  have h_sq : 0 ≤ volumeSquaredChord p x := sq_nonneg _
  nlinarith only [mul_le_of_le_one_left h_sq h_exp₁, h_exp₂]

end YauGap.Sampling
