module

public import YauGap.Spectral.NormalChainACL
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace YauGap.Spectral

/-- The square of an absolutely continuous line has zero derivative
almost everywhere when the value times the derivative vanishes. -/
theorem normal_chain_acl_square_derivative_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hAC : AbsolutelyContinuousOnInterval f a b)
    (hZero : ∀ᵐ s ∂volume.restrict (Icc a b), f s * deriv f s = 0) :
    AbsolutelyContinuousOnInterval (fun s => (f s)^2) a b ∧
      deriv (fun s => (f s)^2) =ᵐ[volume.restrict (Icc a b)] 0 := by
  constructor
  · simpa only [pow_two] using hAC.fun_mul hAC
  · have hDiff : ∀ᵐ s ∂volume.restrict (Icc a b), DifferentiableAt ℝ f s := by
      rw [ae_restrict_iff' measurableSet_Icc]
      simpa only [uIcc_of_le hab] using hAC.ae_differentiableAt
    filter_upwards [hZero, hDiff] with s hs hd
    have hp : deriv (fun s => (f s)^2) s = 2 * (f s * deriv f s) := by
      simpa only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one, mul_assoc] using
        (hd.hasDerivAt.fun_pow 2).deriv
    rw [hp, hs, mul_zero, Pi.zero_apply]

/-- A weighted vanishing gradient can be tested on all lines of a box.
The given chart functional reads the actual coordinate derivative from
the weak gradient on almost every line. -/
theorem normal_chain_acl_square_from_weighted_gradient
    {Y G : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [AddCommGroup G] [Module ℝ G]
    {μ : Measure Y} [μ.IsOpenPosMeasure] {U : Set Y} (hU : IsOpen U)
    (F : ℝ × Y → ℝ) (grad : Y × ℝ → G) (D : Y × ℝ → G →ₗ[ℝ] ℝ)
    {a b : ℝ} (hab : a ≤ b) (hF : ContinuousOn F (Icc a b ×ˢ U))
    (hAC : ∀ᵐ y ∂μ.restrict U, AbsolutelyContinuousOnInterval (fun s => F (s, y)) a b)
    (hDeriv : ∀ᵐ p ∂(μ.restrict U).prod (volume.restrict (Icc a b)),
      deriv (fun s => F (s, p.1)) p.2 = D p (grad p))
    (hZero : ∀ᵐ p ∂(μ.restrict U).prod (volume.restrict (Icc a b)),
      F (p.2, p.1) • grad p = 0) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ y ∈ U, (F (s, y))^2 = (F (t, y))^2 := by
  apply normal_chain_acl_all_fibers (μ := μ) hU (fun p => (F p)^2) hab (hF.pow 2)
  have hScalar : ∀ᵐ p ∂(μ.restrict U).prod (volume.restrict (Icc a b)),
      F (p.2, p.1) * deriv (fun s => F (s, p.1)) p.2 = 0 := by
    filter_upwards [hDeriv, hZero] with p hd h0
    rw [hd]
    simpa only [map_smul, map_zero, smul_eq_mul] using congrArg (D p) h0
  filter_upwards [hAC, Measure.ae_ae_of_ae_prod hScalar] with y hy h0
  exact normal_chain_acl_square_derivative_zero hab hy h0

end YauGap.Spectral
