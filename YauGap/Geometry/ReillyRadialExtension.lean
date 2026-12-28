module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

open scoped ContDiff Topology
open Filter Function Set

namespace YauGap.Geometry

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The radial retraction onto the unit sphere away from the origin. -/
def radialRetraction (x : V) : V := ‖x‖⁻¹ • x

theorem radialRetraction_eq_self_of_norm_eq_one {x : V} (hx : ‖x‖ = 1) :
    radialRetraction x = x := by
  simp [radialRetraction, hx]

theorem radialRetraction_smul_pos {a : ℝ} (ha : 0 < a) (x : V) :
    radialRetraction (a • x) = radialRetraction x := by
  rw [radialRetraction, radialRetraction, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
    smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

theorem contDiffAt_radialRetraction {k : ℕ∞ω} {x : V} (hx : x ≠ 0) :
    ContDiffAt ℝ k radialRetraction x := by
  exact ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

/-- Extend data on the sphere by constancy along its positive radial rays. -/
def radialExtension (f : V → ℝ) : V → ℝ := f ∘ radialRetraction

theorem contDiffAt_radialExtension {k : ℕ∞ω} {x : V} {f : V → ℝ}
    (hx : x ≠ 0) (hf : ContDiffAt ℝ k f (radialRetraction x)) :
    ContDiffAt ℝ k (radialExtension f) x :=
  hf.comp x (contDiffAt_radialRetraction hx)

theorem radialExtension_eq_on_unit (f : V → ℝ) {x : V} (hx : ‖x‖ = 1) :
    radialExtension f x = f x := by
  change f (radialRetraction x) = f x
  rw [radialRetraction_eq_self_of_norm_eq_one hx]

/-- The Euler equation for the radial extension. At differentiable points this follows
from its local constancy on the affine line in the radial direction. -/
theorem fderiv_radialExtension_self (f : V → ℝ) (x : V) :
    fderiv ℝ (radialExtension f) x x = 0 := by
  by_cases hd : DifferentiableAt ℝ (radialExtension f) x
  · let L (t : ℝ) := x + t • x
    have hL0 : L 0 = x := by simp [L]
    have hL : HasDerivAt L x (0 : ℝ) := by
      have h0 : HasDerivAt (fun t : ℝ => t • x) x 0 := by
        simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const x
      exact (hasDerivAt_const_add_iff x).mpr h0
    have hfd : HasFDerivAt (radialExtension f) (fderiv ℝ (radialExtension f) x) (L 0) := by
      rw [hL0]
      exact hd.hasFDerivAt
    have hl := hfd.comp_hasDerivAt (0 : ℝ) hL
    have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), -1 < t := Ioi_mem_nhds (by norm_num)
    have heq : (radialExtension f ∘ L) =ᶠ[𝓝 (0 : ℝ)] fun _ => radialExtension f x := by
      filter_upwards [hNear] with t ht
      have hline : L t = (1 + t : ℝ) • x := by simp [L, add_smul]
      change f (radialRetraction (L t)) = f (radialRetraction x)
      rw [hline, radialRetraction_smul_pos (by linarith : 0 < 1 + t)]
    have hz := (hasDerivAt_const (0 : ℝ) (radialExtension f x)).congr_of_eventuallyEq heq
    exact hl.deriv.symm.trans hz.deriv
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

end

end YauGap.Geometry
