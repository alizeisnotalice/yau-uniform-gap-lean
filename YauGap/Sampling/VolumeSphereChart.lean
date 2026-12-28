module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace YauGap.Sampling

open Metric Set
open scoped InnerProductSpace NNReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- Orthogonal graph coordinates on the hemisphere facing a unit vector. -/
noncomputable def sphereVolumeChart (x : F) (u : (ℝ ∙ x)ᗮ) : F :=
  Real.sqrt (1 - ‖u‖ ^ 2) • x + (u : F)

@[simp] theorem sphereVolumeChart_zero (x : F) : sphereVolumeChart x 0 = x := by
  simp [sphereVolumeChart]

/-- Orthogonal projection is a left inverse of the graph coordinates. -/
theorem sphereVolumeChart_projection (x : F) (u : (ℝ ∙ x)ᗮ) :
    ((ℝ ∙ x)ᗮ).orthogonalProjectionOnto (sphereVolumeChart x u) = u := by
  let T := (ℝ ∙ x)ᗮ
  have hx : T.orthogonalProjectionOnto x = 0 :=
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero x
  change T.orthogonalProjectionOnto (sphereVolumeChart x u) = u
  rw [sphereVolumeChart, map_add, map_smul, hx, smul_zero, zero_add,
    T.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- The graph coordinates take values on the sphere on the unit disk. -/
theorem norm_sphereVolumeChart_eq_one (x : F) (hx : ‖x‖ = 1)
    (u : (ℝ ∙ x)ᗮ) (hu : ‖u‖ ≤ 1) : ‖sphereVolumeChart x u‖ = 1 := by
  have horth : ⟪x, (u : F)⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.property
  have hsqrt : 0 ≤ 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have h_norm2 : ‖sphereVolumeChart x u‖ ^ 2 = 1 := by
    rw [sphereVolumeChart, norm_add_sq_real, real_inner_smul_left, horth, mul_zero, mul_zero,
      add_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hx, mul_one,
      Real.sq_sqrt hsqrt]
    change (1 - ‖u‖ ^ 2) + ‖u‖ ^ 2 = 1
    ring
  nlinarith [norm_nonneg (sphereVolumeChart x u)]

/-- On the half disk the graph has a uniform Lipschitz constant. The
square-root denominator stays bounded below by one. -/
theorem lipschitzOnWith_sphereVolumeChart (x : F) (hx : ‖x‖ = 1) :
    LipschitzOnWith 2 (sphereVolumeChart x) (ball (0 : (ℝ ∙ x)ᗮ) (1 / 2)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  let a := ‖u‖
  let b := ‖v‖
  let g := Real.sqrt (1 - a ^ 2)
  let h := Real.sqrt (1 - b ^ 2)
  have ha : 0 ≤ a := norm_nonneg u
  have hb : 0 ≤ b := norm_nonneg v
  have ha' : a < 1 / 2 := by simpa only [a, mem_ball, dist_zero_right] using hu
  have hb' : b < 1 / 2 := by simpa only [b, mem_ball, dist_zero_right] using hv
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have hh0 : 0 ≤ h := Real.sqrt_nonneg _
  have ha_sq := pow_le_pow_left₀ ha ha'.le 2
  have hb_sq := pow_le_pow_left₀ hb hb'.le 2
  have hgg : g ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith)
  have hhh : h ^ 2 = 1 - b ^ 2 := Real.sq_sqrt (by nlinarith)
  have hg_lower : 1 / 2 ≤ g := by
    by_contra! hsmall
    nlinarith [pow_le_pow_left₀ hg0 hsmall.le 2]
  have hh_lower : 1 / 2 ≤ h := by
    by_contra! hsmall
    nlinarith [pow_le_pow_left₀ hh0 hsmall.le 2]
  have hbound : |g - h| ≤ dist u v := by
    calc
      |g - h| ≤ |g - h| * (g + h) := by
        simpa only [mul_one] using (mul_le_mul_of_nonneg_left (show 1 ≤ g + h by linarith) (abs_nonneg _))
      _ = |(g - h) * (g + h)| := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ g + h)]
      _ = |(b - a) * (b + a)| := by congr 1; nlinarith
      _ = |b - a| * (b + a) := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ b + a)]
      _ ≤ dist u v := by
        have hdiff : |b - a| ≤ dist u v := by
          simpa only [a, b, abs_sub_comm, dist_eq_norm] using abs_norm_sub_norm_le u v
        exact (mul_le_mul_of_nonneg_left (show b + a ≤ 1 by linarith) (abs_nonneg _)).trans
          (by simpa only [mul_one] using hdiff)
  calc
    dist (sphereVolumeChart x u) (sphereVolumeChart x v) =
        ‖(g - h) • x + ((u : F) - (v : F))‖ := by
      rw [sphereVolumeChart, sphereVolumeChart, dist_eq_norm]
      change ‖g • x + (u : F) - (h • x + (v : F))‖ = _
      rw [sub_smul]
      congr 1
      abel
    _ ≤ ‖(g - h) • x‖ + ‖(u : F) - (v : F)‖ := norm_add_le _ _
    _ = |g - h| + dist u v := by
      rw [norm_smul, Real.norm_eq_abs, hx, mul_one, dist_eq_norm]
      rfl
    _ ≤ _ := by norm_num; linarith

/-- The actual chord-ball comparison between the tangent disk and the
sphere follows from the graph Lipschitz estimate and orthogonal projection. -/
theorem sphereVolumeChart_ball_sandwich (x : F) (hx : ‖x‖ = 1)
    {r : ℝ} (hr : 0 < r) (hr_small : r ≤ 1 / 2) :
    sphereVolumeChart x '' ball 0 (r / 2) ⊆ sphere (0 : F) 1 ∩ ball x r ∧
      sphere (0 : F) 1 ∩ ball x r ⊆ sphereVolumeChart x '' ball 0 r := by
  let T := (ℝ ∙ x)ᗮ
  have h_px : T.orthogonalProjectionOnto x = 0 :=
    Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero x
  constructor
  · rintro _ ⟨u, hu, rfl⟩
    have hu' : ‖u‖ < r / 2 := by simpa only [mem_ball, dist_zero_right] using hu
    refine ⟨mem_sphere.2 (by rw [dist_zero_right]; exact norm_sphereVolumeChart_eq_one x hx u (by linarith)),
      mem_ball.2 ?_⟩
    have h_lip := (lipschitzOnWith_sphereVolumeChart x hx).dist_le_mul u
      (show u ∈ ball 0 (1 / 2) by rw [mem_ball, dist_zero_right]; linarith)
      0 (show (0 : T) ∈ ball 0 (1 / 2) from mem_ball_self (by norm_num))
    rw [sphereVolumeChart_zero, dist_zero_right] at h_lip
    change dist (sphereVolumeChart x u) x ≤ 2 * ‖u‖ at h_lip
    linarith
  · intro y hy
    have hy_norm : ‖y‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hy.1
    have hy_dist : dist y x < r := mem_ball.1 hy.2
    let a := ⟪x, y⟫_ℝ
    have ha : 0 < a := by
      have hsq : dist y x ^ 2 = 2 - 2 * a := by
        rw [dist_comm y x, dist_eq_norm, norm_sub_sq_real, hx, hy_norm]
        dsimp only [a]
        ring
      have hds := pow_le_pow_left₀ (dist_nonneg (x := y) (y := x)) (hy_dist.le.trans hr_small) 2
      nlinarith
    let w : F := y - a • x
    have hw : w ∈ T := by
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.2
      dsimp only [w, a]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx,
        one_pow, mul_one, sub_self]
    let u : T := ⟨w, hw⟩
    have hu_eq : T.orthogonalProjectionOnto y = u := by
      have h := T.orthogonalProjectionOnto_mem_subspace_eq_self u
      change T.orthogonalProjectionOnto (y - a • x) = u at h
      simpa only [map_sub, map_smul, h_px, smul_zero, sub_zero] using h
    have hu : u ∈ ball (0 : T) r := by
      have hp := T.lipschitzWith_orthogonalProjectionOnto.dist_le_mul y x
      rw [hu_eq, h_px] at hp
      exact mem_ball.2 ((by simpa only [NNReal.coe_one, one_mul] using hp : dist u 0 ≤ dist y x).trans_lt hy_dist)
    have h_decompose : y = a • x + (u : F) := by simp [u, w]
    have horth : ⟪x, (u : F)⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
    have h_norm_sq : 1 = a ^ 2 + ‖u‖ ^ 2 := by
      calc
        1 = ‖y‖ ^ 2 := by rw [hy_norm, one_pow]
        _ = a ^ 2 + ‖u‖ ^ 2 := by
          rw [h_decompose, norm_add_sq_real, real_inner_smul_left, horth, mul_zero, mul_zero,
            add_zero, norm_smul, Real.norm_eq_abs, abs_of_pos ha, hx, mul_one]
          rfl
    refine ⟨u, hu, ?_⟩
    rw [sphereVolumeChart, show 1 - ‖u‖ ^ 2 = a ^ 2 by linarith, Real.sqrt_sq ha.le]
    exact h_decompose.symm

end YauGap.Sampling
