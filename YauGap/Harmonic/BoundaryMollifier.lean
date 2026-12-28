module

public import YauGap.Definitions
public import YauGap.Harmonic.NormalDistribution
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Smoothing distributional derivatives entirely inside their open domain -/

@[expose] public noncomputable section

open scoped ContDiff Convolution Distributions MeasureTheory Topology
open Filter Function MeasureTheory Set TopologicalSpace Metric

namespace YauGap.Harmonic

open Geometry

variable {n : ℕ} {W : Opens (E n)}

/-- Convolution is written with the distribution representative as its first factor. -/
def mollify (ρ f : E n → ℝ) : E n → ℝ :=
  f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ

theorem contDiff_mollify {ρ f : E n → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hf : LocallyIntegrable f volume) : ContDiff ℝ ∞ (mollify ρ f) :=
  hc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf hρ

/-- If the kernel centered at x is supported inside W, the derivative of the smoothed
function is the smoothing of its distributional derivative. -/
theorem directionalDerivative_mollify {ρ f g : E n → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hc : HasCompactSupport ρ) (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (v x : E n) (hW : tsupport (fun y => ρ (x-y)) ⊆ W)
    (h : distributionDerivative v (Distribution.ofFun W f volume ⊤) =
      Distribution.ofFun W g volume ⊤) :
    directionalDerivative (mollify ρ f) v x = mollify ρ g x := by
  let φ : 𝓓(W, ℝ) := ⟨fun y => ρ (x-y), by fun_prop, hc.comp_homeomorph (Homeomorph.subLeft x), hW⟩
  let ψ := testDerivative v φ
  have he := DFunLike.congr_fun h φ
  change -Distribution.ofFun W f volume ⊤ ψ = Distribution.ofFun W g volume ⊤ φ at he
  rw [Distribution.ofFun_apply (hf.locallyIntegrableOn W),
    Distribution.ofFun_apply (hg.locallyIntegrableOn W)] at he
  have hψ (y : E n) : ψ y = -fderiv ℝ ρ (x-y) v := by
    rw [testDerivative_apply]
    have hd : HasFDerivAt (fun y : E n => x-y) (-(ContinuousLinearMap.id ℝ (E n))) y := by
      exact (hasFDerivAt_id y).const_sub x
    rw [directionalDerivative, show (φ : E n → ℝ) = ρ ∘ (fun z => x-z) from rfl,
      ((hρ.differentiable (by simp) (x-y)).hasFDerivAt.comp y hd).fderiv]
    change fderiv ℝ ρ (x-y) (-v) = -fderiv ℝ ρ (x-y) v
    exact map_neg _ _
  simp only [hψ, neg_smul, integral_neg, neg_neg] at he
  have hd := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf
    (hρ.of_le (by simp)) x
  have hI := (hc.fderiv ℝ).convolutionExists_right
    ((ContinuousLinearMap.mul ℝ ℝ).precompR (E n)) hf
    (hρ.continuous_fderiv (by simp)) x
  rw [directionalDerivative, mollify, hd.fderiv, convolution, ContinuousLinearMap.integral_apply hI]
  change (∫ y, f y * fderiv ℝ ρ (x-y) v) = ∫ y, g y * ρ (x-y)
  change (∫ y, fderiv ℝ ρ (x-y) v • f y) = ∫ y, ρ (x-y) • g y at he
  simpa only [smul_eq_mul, mul_comm (f _), mul_comm (g _)] using he

theorem directionalDerivative_mollify_bump (ρ : ContDiffBump (0 : E n))
    {f g : E n → ℝ} (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (v x : E n) (hx : closedBall x ρ.rOut ⊆ W)
    (h : distributionDerivative v (Distribution.ofFun W f volume ⊤) =
      Distribution.ofFun W g volume ⊤) :
    directionalDerivative (mollify (ρ.normed volume) f) v x =
      mollify (ρ.normed volume) g x := by
  apply directionalDerivative_mollify ρ.contDiff_normed ρ.hasCompactSupport_normed hf hg v x _ h
  change tsupport ((ρ.normed volume) ∘ (Homeomorph.subLeft x)) ⊆ W
  rw [tsupport_comp_eq_preimage, ρ.tsupport_normed_eq]
  intro y hy
  apply hx
  simpa [mem_preimage, dist_eq_norm, norm_sub_rev] using hy

end YauGap.Harmonic
