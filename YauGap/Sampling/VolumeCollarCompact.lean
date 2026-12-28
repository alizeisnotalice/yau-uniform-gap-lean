module

public import YauGap.Sampling.VolumeCollarAtlas
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace YauGap.Sampling

open Filter Metric Set
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- A compact cutoff support supplies all the derivative and normal
Lipschitz constants needed for the local collar replacement. -/
theorem exists_volumeCollarData_of_compact
    (ψ : F → ℝ) (Y : F → E × ℝ) (a b : E × ℝ → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {O K : Set F} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hY : ContDiffOn ℝ ∞ Y O) (h_trace : ∀ u, a (u, 0) = b (u, 0)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K,
      |ψ x| ≤ L ∧ ‖fderiv ℝ ψ x‖ ≤ L ∧ ‖fderiv ℝ Y x‖ ≤ L ∧
      |a ((Y x).1, 0)| ≤ L ∧ |a (Y x)| ≤ L ∧ |b (Y x)| ≤ L ∧
      ‖fderiv ℝ (fun p : E × ℝ => a (p.1, 0)) (Y x)‖ ≤ L ∧
      ‖fderiv ℝ a (Y x)‖ ≤ L ∧ ‖fderiv ℝ b (Y x)‖ ≤ L ∧
      |a (Y x) - a ((Y x).1, 0)| ≤ L * |(Y x).2| ∧
      |b (Y x) - a ((Y x).1, 0)| ≤ L * |(Y x).2| := by
  have h_Ycont : ContinuousOn Y K := hY.continuousOn.mono hKO
  obtain ⟨R, hR⟩ := (hK.image_of_continuousOn h_Ycont).isBounded.subset_ball 0
  let B := closedBall (0 : E × ℝ) R
  have h_B : IsCompact B := isCompact_closedBall _ _
  let a₀ (p : E × ℝ) := a (p.1, 0)
  have ha₀ : ContDiff ℝ ∞ a₀ := ha.comp (contDiff_fst.prodMk contDiff_const)
  have h_ψcont : Continuous (fun x => |ψ x|) := continuous_abs.comp hψ.continuous
  have h_ψdiff : Continuous (fun x => ‖fderiv ℝ ψ x‖) := (hψ.continuous_fderiv (by simp)).norm
  have h_Ydiff : ContinuousOn (fun x => ‖fderiv ℝ Y x‖) K :=
    (hY.continuousOn_fderiv_of_isOpen hO (by simp)).norm.mono hKO
  have h_acont : Continuous (fun p => |a p|) := continuous_abs.comp ha.continuous
  have h_bcont : Continuous (fun p => |b p|) := continuous_abs.comp hb.continuous
  have h_adiff : Continuous (fun p => ‖fderiv ℝ a p‖) := (ha.continuous_fderiv (by simp)).norm
  have h_bdiff : Continuous (fun p => ‖fderiv ℝ b p‖) := (hb.continuous_fderiv (by simp)).norm
  have h_a₀diff : Continuous (fun p => ‖fderiv ℝ a₀ p‖) := (ha₀.continuous_fderiv (by simp)).norm
  let H (x : F) := |ψ x| + ‖fderiv ℝ ψ x‖ + ‖fderiv ℝ Y x‖
  let G (p : E × ℝ) := |a p| + |b p| + ‖fderiv ℝ a p‖ + ‖fderiv ℝ b p‖ + ‖fderiv ℝ a₀ p‖
  have h_H : ContinuousOn H K := (h_ψcont.continuousOn.add h_ψdiff.continuousOn).add h_Ydiff
  have h_G : Continuous G := (((h_acont.add h_bcont).add h_adiff).add h_bdiff).add h_a₀diff
  obtain ⟨C₁, h₁⟩ := hK.bddAbove_image h_H
  obtain ⟨C₂, h₂⟩ := h_B.bddAbove_image h_G.continuousOn
  let L := max 0 (max C₁ C₂)
  have hL : 0 ≤ L := le_max_left _ _
  have h_CL (p : E × ℝ) (hp : p ∈ B) : G p ≤ L :=
    (h₂ ⟨p, hp, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h_a (p : E × ℝ) (hp : p ∈ B) : ‖fderiv ℝ a p‖ ≤ L := by
    have h := h_CL p hp
    dsimp only [G] at h
    linarith [abs_nonneg (a p), abs_nonneg (b p), norm_nonneg (fderiv ℝ b p), norm_nonneg (fderiv ℝ a₀ p)]
  have h_b (p : E × ℝ) (hp : p ∈ B) : ‖fderiv ℝ b p‖ ≤ L := by
    have h := h_CL p hp
    dsimp only [G] at h
    linarith [abs_nonneg (a p), abs_nonneg (b p), norm_nonneg (fderiv ℝ a p), norm_nonneg (fderiv ℝ a₀ p)]
  refine ⟨L, hL, ?_⟩
  intro x hx
  let p := Y x
  let q : E × ℝ := (p.1, 0)
  have h₁x : H x ≤ L := (h₁ ⟨x, hx, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hp : p ∈ B := ball_subset_closedBall (hR ⟨x, hx, rfl⟩)
  have h_qp : ‖q‖ ≤ ‖p‖ := by simp [q, Prod.norm_def, norm_nonneg]
  have hq : q ∈ B := by
    exact mem_closedBall.2 (by simpa only [dist_zero_right] using h_qp.trans (by simpa [B] using hp))
  have h₀p := h_CL p hp
  have h₀q := h_CL q hq
  have h_dist : ‖p - q‖ = |p.2| := by simp [q, Prod.norm_def, Real.norm_eq_abs]
  have hd_a := Convex.norm_image_sub_le_of_norm_fderiv_le (fun t _ => ha.differentiable (by simp) t)
    h_a (convex_closedBall (0 : E × ℝ) R) hq hp
  have hd_b := Convex.norm_image_sub_le_of_norm_fderiv_le (fun t _ => hb.differentiable (by simp) t)
    h_b (convex_closedBall (0 : E × ℝ) R) hq hp
  rw [h_dist, Real.norm_eq_abs] at hd_a hd_b
  change |b p - b (p.1, 0)| ≤ L * |p.2| at hd_b
  rw [← h_trace p.1] at hd_b
  dsimp only [H] at h₁x
  dsimp only [G] at h₀p h₀q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h_a p hp, h_b p hp, hd_a, hd_b⟩
  · linarith [norm_nonneg (fderiv ℝ ψ x), norm_nonneg (fderiv ℝ Y x)]
  · linarith [abs_nonneg (ψ x), norm_nonneg (fderiv ℝ Y x)]
  · linarith [abs_nonneg (ψ x), norm_nonneg (fderiv ℝ ψ x)]
  · linarith [abs_nonneg (b q), norm_nonneg (fderiv ℝ a q), norm_nonneg (fderiv ℝ b q),
      norm_nonneg (fderiv ℝ a₀ q)]
  · linarith [abs_nonneg (b p), norm_nonneg (fderiv ℝ a p), norm_nonneg (fderiv ℝ b p),
      norm_nonneg (fderiv ℝ a₀ p)]
  · linarith [abs_nonneg (a p), norm_nonneg (fderiv ℝ a p), norm_nonneg (fderiv ℝ b p),
      norm_nonneg (fderiv ℝ a₀ p)]
  · linarith [abs_nonneg (a p), abs_nonneg (b p), norm_nonneg (fderiv ℝ a p),
      norm_nonneg (fderiv ℝ b p)]

end YauGap.Sampling
