module

public import YauGap.Sampling.VolumeHeatCost
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace ProbabilityTheory

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Parseval for the squared real coefficients of the actual Hilbert
basis. -/
theorem heatBasis_hasSum_sq (e : HilbertBasis ι ℝ H) (u : H) :
    HasSum (fun i => ⟪e i, u⟫_ℝ ^ 2) (‖u‖ ^ 2) := by
  simpa only [Real.norm_eq_abs, sq_abs] using e.hasSum_norm_inner_sq u

/-- A symmetric heat operator acting diagonally on the Hilbert basis
has the claimed quadratic form with the same squared coefficients. -/
theorem heatBasis_hasSum_quadratic (e : HilbertBasis ι ℝ H) (P : H →L[ℝ] H)
    (h_sym : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (eig : ι → ℝ) (r : ℝ) (h_eigen : ∀ i, P (e i) = Real.exp (-(r ^ 2 * eig i)) • e i)
    (u : H) :
    HasSum (fun i => Real.exp (-(r ^ 2 * eig i)) * ⟪e i, u⟫_ℝ ^ 2) ⟪u, P u⟫_ℝ := by
  have h_term (i : ι) : ⟪u, e i⟫_ℝ * ⟪e i, P u⟫_ℝ =
      Real.exp (-(r ^ 2 * eig i)) * ⟪e i, u⟫_ℝ ^ 2 := by
    rw [← h_sym (e i) u, h_eigen, real_inner_smul_left, real_inner_comm (e i) u]
    ring
  simpa only [h_term] using e.hasSum_inner_mul_inner u (P u)

/-- Identifying the intrinsic heat kernel's quadratic form with its
self-adjoint operator on the actual Hilbert space supplies the spectral
fluctuation estimate without a separate Parseval input. -/
theorem lintegral_volumeHeatFluctuation_le_of_hilbertBasis
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (κ : Kernel X X) [IsMarkovKernel κ] (h_stat : κ ∘ₘ μ = μ)
    (z : X → ℝ) (hz : Measurable z) {L : ℝ} (hL : 0 ≤ L) (h_bound : ∀ x, |z x| ≤ L)
    (e : HilbertBasis ι ℝ H) (P : H →L[ℝ] H)
    (h_sym : ∀ x y : H, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (eig : ι → ℝ) (heig : ∀ i, 0 ≤ eig i) (r : ℝ)
    (h_eigen : ∀ i, P (e i) = Real.exp (-(r ^ 2 * eig i)) • e i)
    (u : H) (h_norm : (∫ x, z x ^ 2 ∂μ) = ‖u‖ ^ 2)
    (h_cross : (∫ x, z x * (∫ y, z y ∂κ x) ∂μ) = ⟪u, P u⟫_ℝ)
    (h_energy : Summable (fun i => eig i * ⟪e i, u⟫_ℝ ^ 2)) :
    (∫⁻ x, volumeHeatFluctuation κ z x ∂μ) ≤
      ENNReal.ofReal (2 * ∑' i, eig i * ⟪e i, u⟫_ℝ ^ 2) * ENNReal.ofReal (r ^ 2) :=
  lintegral_volumeHeatFluctuation_le_dirichlet_of_expansion μ κ h_stat z hz hL h_bound eig
    (fun i => ⟪e i, u⟫_ℝ ^ 2) heig (fun _ => sq_nonneg _) r (heatBasis_hasSum_sq e u).summable h_energy
    (h_norm.trans (heatBasis_hasSum_sq e u).tsum_eq.symm)
    (h_cross.trans (heatBasis_hasSum_quadratic e P h_sym eig r h_eigen u).tsum_eq.symm)

end YauGap.Sampling
