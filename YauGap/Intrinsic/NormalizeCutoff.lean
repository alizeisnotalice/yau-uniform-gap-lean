module

public import YauGap.Intrinsic.SpectralSelection

/-! # Area-probability normalization after the intrinsic cutoff -/

@[expose] public noncomputable section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology
open Filter MeasureTheory Set

namespace YauGap.Intrinsic

open Resolvent

variable {n : ℕ} {M : Set (E (n+2))} (hM : Hypersurface M) (hn : 0 < n)

/-- Surface area and the corresponding probability measure. -/
def area (M : Set (E (n+2))) : ℝ := (surfaceMeasure M).real univ

def areaProbability (M : Set (E (n+2))) : Measure (E (n+2)) :=
  ENNReal.ofReal (area M)⁻¹ • surfaceMeasure M

include hM in
theorem area_pos : 0 < area M := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  exact ENNReal.toReal_pos (surfaceMeasure_pos hM).ne' (measure_ne_top _ _)

include hM in
theorem integral_areaProbability (f : E (n+2) → ℝ) :
    ∫ x, f x ∂areaProbability M = (∫ x, f x ∂surfaceMeasure M) / area M := by
  rw [areaProbability, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (area_pos hM).le),
    smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem graphCoefficient_smul (p : graphClosure hM) (c : ℝ) (i : SpectralIndex hM) :
    graphCoefficient hM (c • p) i = c * graphCoefficient hM p i := by
  unfold graphCoefficient
  rw [map_smul]
  exact real_inner_smul_right _ _ _

theorem bandFunction_smul (B : ℝ) (p : graphClosure hM) (c : ℝ) :
    bandFunction hM hn B (c • p) = fun x => c * bandFunction hM hn B p x := by
  funext x
  simp only [bandFunction, synthesize, graphCoefficient_smul, Finset.mul_sum, mul_assoc]

theorem bandResidual_smul (B ℓ : ℝ) (p : graphClosure hM) (c : ℝ) :
    bandResidual hM hn B ℓ (c • p) = fun x => c * bandResidual hM hn B ℓ p x := by
  funext x
  simp only [bandResidual, synthesize, graphCoefficient_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem smooth_band_mass_split {f : E (n+2) → ℝ} (hf : ContDiff ℝ ∞ f) (B : ℝ) :
    let p := smoothGraphVector hM f hf
    let u := bandFunction hM hn B p
    surfaceMass M f = surfaceMass M u + surfaceMass M (fun x => f x-u x) := by
  dsimp only
  let p := smoothGraphVector hM f hf
  let u := bandFunction hM hn B p
  have hu := bandFunction_smooth hM hn B p
  have h := scalarMass_band_split hM hn B p
  rw [← graph_sub_bandGraph_smooth hM hn hf B] at h
  change ‖surfaceL2 hM f hf.continuous‖^2 =
    ‖surfaceL2 hM u hu.continuous‖^2 + ‖surfaceL2 hM (fun x => f x-u x) (hf.sub hu).continuous‖^2 at h
  simpa only [surfaceL2_norm_sq hM] using h

/-- The reflection loses at most the discarded L² mass under a contractive cutoff. -/
theorem band_reflection_norm_sq (T : ScalarL2 M →L[ℝ] ScalarL2 M)
    (hT : ∀ x, ‖T x‖ ≤ ‖x‖) {f : E (n+2) → ℝ} (hf : ContDiff ℝ ∞ f) (B : ℝ) :
    let u := bandFunction hM hn B (smoothGraphVector hM f hf)
    ‖T (surfaceL2 hM u (bandFunction_smooth hM hn B (smoothGraphVector hM f hf)).continuous)‖^2 ≤
      2 * (‖T (surfaceL2 hM f hf.continuous)‖^2 + surfaceMass M (fun x => f x-u x)) := by
  dsimp only
  let p := smoothGraphVector hM f hf
  let u := bandFunction hM hn B p
  have hu := bandFunction_smooth hM hn B p
  let v := surfaceL2 hM f hf.continuous
  let w := surfaceL2 hM (fun x => f x-u x) (hf.sub hu).continuous
  have hw : v-w = surfaceL2 hM u hu.continuous := by
    change surfaceL2 hM f hf.continuous - surfaceL2 hM (fun x => f x-u x) (hf.sub hu).continuous = _
    rw [surfaceL2_sub hM hf.continuous hu.continuous]
    abel
  rw [← hw, map_sub]
  have hTw : ‖T w‖^2 ≤ surfaceMass M (fun x => f x-u x) := by
    rw [← surfaceL2_norm_sq hM (hf.sub hu).continuous]
    exact pow_le_pow_left₀ (norm_nonneg _) (hT w) _
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _).trans (by
    nlinarith only [hTw, sq_nonneg (‖T v‖-‖T w‖)])

end YauGap.Intrinsic
