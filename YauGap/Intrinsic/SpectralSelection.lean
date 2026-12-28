module

public import YauGap.Intrinsic.Estimates
public import YauGap.ChoiWang

/-! # The actual intrinsic cutoff at `3n/4` -/

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory
open Filter MeasureTheory Set

namespace YauGap.Intrinsic

open Resolvent

variable {n : ℕ} {M : Set (E (n+2))} (hM : Hypersurface M) (hn : 0 < n)

include hn in
theorem eigenvalue_ge_half (i : SpectralIndex hM) (hi : 0 < eigenvalue i) :
    (n:ℝ)/2 ≤ eigenvalue i := by
  refine (positiveSpectrum_gt_half hM hn (l := eigenvalue i) ?_).le
  refine Green.mem_of_eigenfunction hi (modeFunction_smooth hM hn i) ?_ (modeFunction_laplacian hM hn i)
  by_contra! hzero
  apply (fullSpectralBasis hM).orthonormal.ne_zero i
  rw [← surfaceL2_modeFunction hM hn i]
  apply Lp.ext
  have hm : ∀ᵐ x ∂surfaceMeasure M, x ∈ M :=
    ae_restrict_mem hM.1.measurableSet
  filter_upwards [surfaceL2_ae hM _ (modeFunction_smooth hM hn i).continuous,
    hm, Lp.coeFn_zero (μ := surfaceMeasure M) (p := 2) (E := ℝ)] with x hx hm hz
  exact hx.trans ((hzero x hm).trans hz.symm)

/-- The projected function and its residual are the real smooth spectral synthesis.
The cutoff controls the squared H¹ loss and the squared L² residual by the original defect. -/
theorem smooth_cutoff_estimates {f : E (n+2) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hmean : (∫ x, f x ∂surfaceMeasure M) = 0) :
    let p := smoothGraphVector hM f hf
    let u := bandFunction hM hn (3*(n:ℝ)/4) p
    let r := bandResidual hM hn (3*(n:ℝ)/4) ((n:ℝ)/2) p
    let B := dirichletEnergy M f - (n:ℝ)/2*surfaceMass M f
    ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ r ∧ (∫ x, u x ∂surfaceMeasure M) = 0 ∧
      Green.IsLaplacian M u (fun x => -(r x + (n:ℝ)/2*u x)) ∧
      ((n:ℝ)/4)/(1+3*(n:ℝ)/4) *
        (surfaceMass M (fun x => f x-u x) + dirichletEnergy M (fun x => f x-u x)) ≤ B ∧
      dirichletEnergy M u - (n:ℝ)/2*surfaceMass M u ≤ B ∧
      surfaceMass M r ≤ (n:ℝ)/4*B := by
  dsimp only
  let p := smoothGraphVector hM f hf
  let B := 3*(n:ℝ)/4
  let u := bandFunction hM hn B p
  have hu := bandFunction_smooth hM hn B p
  have hp : ⟪Jambient hM p, surfaceOneL2 hM⟫_ℝ = 0 :=
    (inner_surfaceL2_one hM hf.continuous).trans hmean
  have huMean : (∫ x, u x ∂surfaceMeasure M) = 0 :=
    (inner_surfaceL2_one hM hu.continuous).symm.trans (bandGraph_mean_zero hM hn B p)
  have hG := eigenvalue_ge_half hM hn
  have hhigh := high_frequency_graph_loss hM hn hG p hp
  rw [← graph_sub_bandGraph_smooth hM hn hf B, graph_norm_sq] at hhigh
  change ((n:ℝ)/4)/(1+3*(n:ℝ)/4) * (‖surfaceL2 hM (fun x => f x-u x) (hf.sub hu).continuous‖^2 +
    ‖surfaceGradientL2 hM (fun x => f x-u x) ((hf.sub hu).of_le (by simp))‖^2) ≤
      graphDefect hM ((n:ℝ)/2) p at hhigh
  rw [surfaceL2_norm_sq, surfaceGradientL2_norm_sq, graphDefect_smoothGraphVector] at hhigh
  have hlow := graphDefect_band_le hM hn hG B p hp
  change graphDefect hM ((n:ℝ)/2) (smoothGraphVector hM u hu) ≤ graphDefect hM ((n:ℝ)/2) p at hlow
  rw [graphDefect_smoothGraphVector, graphDefect_smoothGraphVector] at hlow
  have hr := low_frequency_residual_mass hM hn hG p hp
  rw [graphDefect_smoothGraphVector] at hr
  exact ⟨hu,bandResidual_smooth hM hn _ _ _,huMean,bandFunction_laplacian hM hn _ _ _,hhigh,hlow,hr⟩

end YauGap.Intrinsic
