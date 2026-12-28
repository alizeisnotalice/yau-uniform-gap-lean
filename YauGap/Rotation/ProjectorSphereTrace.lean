module

public import YauGap.Rotation.ProjectorSphereChartTransfer
public import YauGap.Rotation.ProjectorTraceCutoff
public import YauGap.Sampling.VolumeSphereSmooth
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

open Filter MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal InnerProductSpace MeasureTheory NNReal Topology

namespace YauGap.Rotation

open YauGap.Sampling

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

local notation "T" x => (ℝ ∙ x)ᗮ

private theorem sphericalTrace_coefficients {κ r V L : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r)
    (hV : 0 < V) (E₀ E₁ : ℝ≥0∞) :
    ENNReal.ofReal (2 * κ / (V * r)) * E₀ +
      ENNReal.ofReal (8 * κ * r / V) * (ENNReal.ofReal (2 * (L / r) ^ 2) * E₀ + 2 * (4 * E₁)) =
      ENNReal.ofReal ((2 + 16 * L ^ 2) * κ / (V * r)) * E₀ +
        ENNReal.ofReal (64 * κ * r / V) * E₁ := by
  have hA : 0 ≤ 8 * κ * r / V := by positivity
  have hB : 0 ≤ 2 * κ / (V * r) := by positivity
  have hC : 0 ≤ (8 * κ * r / V) * (2 * (L / r) ^ 2) := by positivity
  have h₁ : 2 * κ / (V * r) + (8 * κ * r / V) * (2 * (L / r) ^ 2) =
      (2 + 16 * L ^ 2) * κ / (V * r) := by
    field_simp [hr.ne', hV.ne']
    ring
  have h₂ : (8 * κ * r / V) * 8 = 64 * κ * r / V := by ring
  rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hA,
    ← add_assoc, ← add_mul, ← ENNReal.ofReal_add hB hC, h₁]
  rw [← mul_assoc 2 4 E₁, show (2 : ℝ≥0∞) * 4 = ENNReal.ofReal 8 by norm_num,
    ← mul_assoc, ← ENNReal.ofReal_mul hA, h₂]

/-- The actual smooth spherical trace estimate on a chart with a supported
cutoff. Surface growth is used only at centers of the active graph patch.
The volume and first derivative terms use the geometric spherical area and
the spherical gradient on the cutoff neighborhood. -/
theorem projector_sphere_trace_cutoff (n : ℕ) (hDim : Module.finrank ℝ F = n + 2)
    (x : F) (hx : ‖x‖ = 1) (μ : Measure F) [IsFiniteMeasure μ]
    {r κ : ℝ} (hr : 0 < r) (hκ : 0 ≤ κ)
    {A K : Set (T x)} (hA : MeasurableSet A) (hAK : A ⊆ K)
    (hK : IsClosed K) (hKsmall : K ⊆ ball 0 (1 / 2))
    (hGrowth : ∀ q ∈ sphereVolumeChart x '' A, ∀ l : ℝ, 0 < l → l ≤ 6 * r →
      μ (ball q l) ≤ ENNReal.ofReal (κ * l ^ n))
    {ψ : (T x) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψA : ∀ u ∈ A, ψ u = 1)
    (hψK : ∀ u ∉ K, ψ u = 0) (hψ₀ : ∀ u, ‖ψ u‖ ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hDψ : ∀ u, ‖fderiv ℝ ψ u‖ ≤ L / r)
    {Z : F → ℝ} (hZ : ContDiff ℝ 1 Z) :
    let V := (volume (closedBall (0 : T x) 1)).toReal
    let κ' := κ * (6 : ℝ) ^ n
    let B := sphereVolumeChart x '' K
    (∫⁻ q in sphereVolumeChart x '' A, ENNReal.ofReal (‖Z q‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal ((2 + 16 * L ^ 2) * κ' / (V * r)) *
        (∫⁻ q in B, ENNReal.ofReal (‖Z q‖ ^ 2) ∂(μHE[n + 1] : Measure F)) +
      ENNReal.ofReal (64 * κ' * r / V) *
        ∫⁻ q in B, ENNReal.ofReal (‖sphereVolumeGradient Z q‖ ^ 2) ∂(μHE[n + 1] : Measure F) := by
  let D := sphereVolumeChart x
  let D' := sphereVolumeSmoothChart x
  let κ' := κ * (6 : ℝ) ^ n
  let μ' := (μ.comap D).restrict A
  let B := D '' K
  let V := (volume (closedBall (0 : T x) 1)).toReal
  let E₀ := ∫⁻ q in B, ENNReal.ofReal (‖Z q‖ ^ 2) ∂(μHE[n + 1] : Measure F)
  let E₁ := ∫⁻ q in B, ENNReal.ofReal (‖sphereVolumeGradient Z q‖ ^ 2) ∂(μHE[n + 1] : Measure F)
  let Y := fun u : T x ↦ ‖D' u‖ ^ 2 * Z (D' u)
  have hx₀ : x ≠ 0 := by intro h; simp [h] at hx
  have : Fact (Module.finrank ℝ F = n + 1 + 1) := ⟨by omega⟩
  have hT : Module.finrank ℝ (T x) = n + 1 := Submodule.finrank_orthogonal_span_singleton hx₀
  have : Nontrivial (T x) := Module.finrank_pos_iff.mp (by rw [hT]; omega)
  have hV : 0 < V := projector_unitBall_volume_pos (T x)
  have : IsFiniteMeasure μ' := projector_sphereChart_active_isFinite x μ A
  have hκ' : 0 ≤ κ' := by dsimp only [κ']; positivity
  have hg : ∀ s : ℝ, 0 < s → s ≤ r → ∀ u,
      μ' (closedBall u s) ≤ ENNReal.ofReal (κ' * s ^ n) :=
    projector_sphereChart_growth n x hx μ (hAK.trans hKsmall) hGrowth
  have hD' : ContDiff ℝ 1 D' := (contDiff_sphereVolumeSmoothChart x).of_le (by simp)
  have hY : ContDiff ℝ 1 Y := (hD'.norm_sq ℝ).mul (hZ.comp hD')
  have hSupp : Function.support Y ⊆ closedBall (0 : T x) (3 / 4) := by
    intro u hu
    by_contra h
    have hd : (3 / 4 : ℝ) ≤ dist u (0 : T x) :=
      (lt_of_not_ge (fun h' ↦ h (mem_closedBall.mpr h'))).le
    have hz : sphereVolumeChartBump x u = 0 :=
      (sphereVolumeChartBump x).zero_of_le_dist hd
    exact hu (by simp [Y, D', sphereVolumeSmoothChart, hz])
  have hYC : HasCompactSupport Y :=
    (isCompact_closedBall (0 : T x) (3 / 4)).of_isClosed_subset isClosed_closure
      (closure_minimal hSupp isClosed_closedBall)
  have hY₂ : MemLp Y 2 volume := hY.continuous.memLp_of_hasCompactSupport hYC
  have hDY₂ : MemLp (fderiv ℝ Y) 2 volume :=
    (hY.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (HasCompactSupport.fderiv (𝕜 := ℝ) hYC)
  have hYe (u : T x) (hu : u ∈ ball 0 (1 / 2)) : Y u = Z (D u) := by
    have hDu : D' u = D u := sphereVolumeSmoothChart_eq x u (ball_subset_closedBall hu)
    have hN : ‖D u‖ = 1 := norm_sphereVolumeChart_eq_one x hx u (by
      have hun := mem_ball.mp hu
      rw [dist_zero_right] at hun
      linarith)
    simp [Y, hDu, hN]
  have hYder (u : T x) (hu : u ∈ ball 0 (1 / 2)) :
      ‖fderiv ℝ Y u‖ ≤ 2 * ‖sphereVolumeGradient Z (D u)‖ := by
    have hd : Y =ᶠ[𝓝 u] Z ∘ D' := by
      filter_upwards [isOpen_ball.mem_nhds hu] with v hv
      exact (hYe v hv).trans (congrArg Z (sphereVolumeSmoothChart_eq x v
        (ball_subset_closedBall hv))).symm
    rw [hd.fderiv_eq]
    exact norm_fderiv_sphereVolumeSmoothChart_comp_le Z hZ x hx u hu
  have hI₀ : (∫⁻ u in K, ENNReal.ofReal (‖Y u‖ ^ 2)) ≤ E₀ := by
    refine (setLIntegral_congr_fun hK.measurableSet (fun u hu ↦ ?_)).trans_le
      (projector_sphereChart_volume_lower x hx (n + 1) hT hKsmall (fun q ↦ ENNReal.ofReal (‖Z q‖ ^ 2)))
    rw [hYe u (hKsmall hu)]
  have hI₁ : (∫⁻ u in K, ENNReal.ofReal (‖fderiv ℝ Y u‖ ^ 2)) ≤ 4 * E₁ := by
    calc
      _ ≤ ∫⁻ u in K, 4 * ENNReal.ofReal (‖sphereVolumeGradient Z (D u)‖ ^ 2) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) hK.measurableSet] with u hu
        have he := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg (fderiv ℝ Y u))
          (hYder u (hKsmall hu)) 2)
        rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg (2 : ℝ)),
          show ENNReal.ofReal ((2 : ℝ) ^ 2) = 4 by norm_num] at he
        exact he
      _ ≤ 4 * E₁ := by
        rw [lintegral_const_mul' _ _ (by norm_num)]
        gcongr
        exact projector_sphereChart_volume_lower x hx (n + 1) hT hKsmall
          (fun q ↦ ENNReal.ofReal (‖sphereVolumeGradient Z q‖ ^ 2))
  have hE := projector_euclidean_trace_cutoff n hT hr hκ' hg hK hψ hψK hψ₀ hL hDψ hY hY₂ hDY₂
  change (∫⁻ q in D '' A, ENNReal.ofReal (‖Z q‖ ^ 2) ∂μ) ≤ _
  rw [← projector_sphereChart_lintegral x μ A]
  calc
    _ = ∫⁻ u, ENNReal.ofReal (‖ψ u • Y u‖ ^ 2) ∂μ' := by
      apply setLIntegral_congr_fun hA
      intro u hu
      change ENNReal.ofReal (‖Z (D u)‖ ^ 2) = ENNReal.ofReal (‖ψ u • Y u‖ ^ 2)
      rw [hψA u hu, one_smul, hYe u (hKsmall (hAK hu))]
    _ ≤ _ := hE
    _ ≤ ENNReal.ofReal (2 * κ' / (V * r)) * E₀ +
        ENNReal.ofReal (8 * κ' * r / V) * (ENNReal.ofReal (2 * (L / r) ^ 2) * E₀ + 2 * (4 * E₁)) :=
      by gcongr
    _ = _ := sphericalTrace_coefficients hκ' hr hV E₀ E₁

end

end YauGap.Rotation
