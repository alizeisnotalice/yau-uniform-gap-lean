module

public import YauGap.Frequency.Prefix
public import YauGap.Extension.EquatorIntegral
public import YauGap.Hodge.LaplaceRange
public import Mathlib.Analysis.Normed.Operator.Mul

/-! # The equator really has no nonzero mode in the lower band

The argument uses the exact triangular round Laplacian on powers of linear
coordinates and their actual Stone-Weierstrass density. It does not assume
the first round eigenvalue. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric Function
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Frequency

open Geometry Harmonic Extension Hodge Limit

variable {k : ℕ}

theorem round_pair_laplace {f g : E (k+2) → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (∫ q, ⟪roundGradient f q,roundGradient g q⟫_ℝ ∂sphereVolume k) =
      -(∫ q,f q * roundLaplacian g q ∂sphereVolume k) := by
  have H := integrationByParts_roundField (W := roundGradient g)
    (fun q _ => contDiffAt_sphereProjectedGradient_of_contDiffAt hg.contDiffAt)
    (fun q hq => inner_sphereProjectedGradient_position hq) hf
  have hVol : sphereVolume k = (μHE[k+1] : Measure (E (k+2))).restrict (sphere 0 1) := by
    have hMap := map_roundVolume k
    rw [roundVolume,map_comap_subtypeVal isClosed_sphere.measurableSet] at hMap
    exact hMap.symm
  rw [hVol]
  exact H

theorem equator_round_weak {a : ℝ} {F : E ((k+1)+2) → ℝ}
    (hf : ContDiff ℝ ∞ F) (hΔ : Green.IsLaplacian (equator (k+1)) F (fun x => -(a*F x)))
    (i : E (k+2) →ₗᵢ[ℝ] E ((k+1)+2)) (hi : i '' unitSphere k = equator (k+1))
    {g : E (k+2) → ℝ} (hg : ContDiff ℝ ∞ g) :
    (∫ q, (F ∘ i) q * roundLaplacian g q ∂sphereVolume k) =
      -(a * ∫ q,(F ∘ i) q * g q ∂sphereVolume k) := by
  have hM := hypersurface_equator (k+1) (Nat.succ_pos k)
  let G := roundLift i g
  have hG := smooth_roundLift i hg
  have H := Green.weak_of_eigenfunction hM hf hΔ G hG
  have hFi : ContDiff ℝ ∞ (F ∘ i) := hf.comp i.toContinuousLinearMap.contDiff
  rw [equator_dirichlet hi hf hG,roundLift_comp,round_pair_laplace hFi hg] at H
  have hI : surfaceInner (equator (k+1)) F G =
      ∫ q,(F ∘ i) q * g q ∂sphereVolume k := by
    rw [surfaceInner,← map_sphereVolume hi,i.isometry.isClosedEmbedding.measurableEmbedding.integral_map]
    simp only [G,roundLift_apply,Function.comp_apply]
  rw [hI] at H
  linarith only [H]

/-- The continuous integral pairing annihilates all zonal powers whenever
the eigenvalue is strictly between zero and the first round frequency. -/
theorem equator_no_low_eigenvalue_succ {a : ℝ}
    (ha : 0 < a) (hb : a < (k:ℝ)+1) :
    a ∉ positiveSpectrum (equator (k+1)) := by
  intro ha'
  let hM := hypersurface_equator (k+1) (Nat.succ_pos k)
  obtain ⟨F,hF,hne,hΔ⟩ := Green.eigenfunction_of_mem hM ha'
  obtain ⟨i,hi⟩ := exists_equator_isometry k
  let f := F ∘ i
  have hf : ContDiff ℝ ∞ f := hF.comp i.toContinuousLinearMap.contDiff
  let f₀ := roundRestrict f hf.continuous
  let P : C(RoundSphere k,ℝ) →L[ℝ] ℝ :=
    (roundIntegral k).comp (ContinuousLinearMap.mul ℝ _ f₀)
  have hP (g : C(RoundSphere k,ℝ)) : P g = ∫ q, f₀ q*g q ∂roundVolume k := rfl
  have hR (g : E (k+2) → ℝ) (hg : Continuous g) :
      P (roundRestrict g hg) = ∫ q,f q*g q ∂sphereVolume k := by
    rw [hP]
    exact integral_roundRestrict (fun q => f q*g q) (hf.continuous.mul hg)
  have hEq (g : SmoothSphereTests k) :
      P (roundLaplaceLinear k g) = -a * P (roundRestrict g.val (SmoothSphereTests.smooth g).continuous) := by
    change P (roundRestrict (roundLaplacian g.val) (continuous_roundLaplacian (SmoothSphereTests.smooth g))) = _
    rw [hR,hR]
    rw [equator_round_weak hF hΔ i hi (SmoothSphereTests.smooth g)]
    ring
  have hpow (u : E (k+2)) (j : ℕ) : P (zonalLinear k u ^ j) = 0 := by
    induction j using Nat.twoStepInduction with
    | zero =>
      let g : SmoothSphereTests k := ⟨fun _ => 1,by change ContDiff ℝ ∞ (fun _ : E (k+2) => (1:ℝ)); exact contDiff_const⟩
      have h := hEq g
      have hG : roundLaplaceLinear k g = 0 := by
        ext q
        change roundLaplacian (fun _ : E (k+2) => (1:ℝ)) q.val = 0
        -- The globally constant function has zero gradient and divergence.
        unfold roundLaplacian
        have hGrad : roundGradient (fun _ : E (k+2) => (1:ℝ)) = 0 := by
          funext y
          simp [roundGradient,roundProjection,gradient]
        change sphereDivergence (roundGradient (fun _ : E (k+2) => (1:ℝ))) q.val = 0
        rw [hGrad]
        change sphereDivergence (fun _ : E (k+2) => (0:E (k+2))) q.val = 0
        rw [sphereDivergence, (hasFDerivAt_const (𝕜 := ℝ) (0 : E (k+2)) q.val).fderiv]
        simp
      have hG' : roundRestrict g.val (SmoothSphereTests.smooth g).continuous = 1 := rfl
      rw [hG,hG',map_zero] at h
      rw [pow_zero]
      exact (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr ha.ne')
    | one =>
      let g : SmoothSphereTests k := ⟨fun q => ⟪u,q⟫_ℝ,by change ContDiff ℝ ∞ (innerSL ℝ u); exact (innerSL ℝ u).contDiff⟩
      have h := hEq g
      have hG : roundLaplaceLinear k g = (-((k:ℝ)+1)) • zonalLinear k u := by
        ext q
        exact roundLaplacian_zonal_one u (by simpa only [mem_sphere,dist_zero_right] using q.property)
      have hG' : roundRestrict g.val (SmoothSphereTests.smooth g).continuous = zonalLinear k u := rfl
      rw [hG,hG',map_smul,smul_eq_mul] at h
      rw [pow_one]
      by_contra hp
      have h' : -((k:ℝ)+1) = -a := mul_right_cancel₀ hp h
      linarith
    | more j hj hj' =>
      let g : SmoothSphereTests k := ⟨fun q => ⟪u,q⟫_ℝ^(j+2),by change ContDiff ℝ ∞ (fun q => (innerSL ℝ u) q ^ (j+2)); exact (innerSL ℝ u).contDiff.pow _⟩
      let A : ℝ := ((j:ℝ)+2)*((j:ℝ)+1)*‖u‖^2
      let B : ℝ := ((j:ℝ)+2)*((j:ℝ)+k+2)
      have h := hEq g
      have hG : roundLaplaceLinear k g = A • zonalLinear k u ^ j - B • zonalLinear k u ^ (j+2) := by
        ext q
        exact roundLaplacian_zonal_pow u j (by simpa only [mem_sphere,dist_zero_right] using q.property)
      have hG' : roundRestrict g.val (SmoothSphereTests.smooth g).continuous = zonalLinear k u ^ (j+2) := rfl
      rw [hG,hG',map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hj,mul_zero,zero_sub,← neg_mul] at h
      by_contra hp
      have h' : -B = -a := mul_right_cancel₀ hp h
      have hj' : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
      have hk' : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
      dsimp [B] at h'
      nlinarith only [h',hb,hj',hk',mul_nonneg hj' hk',sq_nonneg (j:ℝ)]
  have hspan : powerSpan (zonalLinear k).range ≤ P.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g,j⟩,rfl⟩
    obtain ⟨u,hu⟩ := g.property
    change P ((g:C(RoundSphere k,ℝ))^j) = 0
    rw [←hu]
    exact hpow u j
  have hker : (powerSpan (zonalLinear k).range).topologicalClosure ≤ P.ker :=
    Submodule.topologicalClosure_minimal _ hspan P.isClosed_ker
  rw [zonalLinear_powerSpan_dense] at hker
  have hzero : P f₀ = 0 := hker (Submodule.mem_top)
  have hmass : surfaceMass (equator (k+1)) F > 0 := by
    obtain ⟨x,hx,hxF⟩ := hne
    exact surfaceMass_pos hM hF.continuous hx hxF
  rw [equator_mass hi] at hmass
  rw [hR] at hzero
  have he : (∫ q,f q*f q ∂sphereVolume k) = ∫ q,(F (i q))^2 ∂sphereVolume k := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun q => by simp [f,pow_two])
  rw [he] at hzero
  linarith

theorem equator_first_succ (k : ℕ) :
    IsLeast (positiveSpectrum (equator (k+1))) ((k:ℝ)+1) := by
  constructor
  · simpa only [Nat.cast_succ] using
      Geometry.dimension_mem_positiveSpectrum (Nat.succ_pos k) (hypersurface_equator (k+1) (Nat.succ_pos k))
  · intro a ha
    exact le_of_not_gt fun hlt => equator_no_low_eigenvalue_succ ha.1 hlt ha

/-- The literal non-tail reading fails for an approaching sequence in every
dimension of the manuscript, if such a sequence exists. -/
theorem equator_prefix_obstruction (hn : 2 ≤ n) (happroach : ApproachesThreshold n) :
    ∃ (M : ℕ → Set (E (n+2))) (l : ℕ → ℝ),
      (∀ i,Hypersurface (M i) ∧ IsLeast (positiveSpectrum (M i)) (l i)) ∧
      Tendsto l atTop (𝓝 ((n:ℝ)/2)) ∧ ¬ Selected M := by
  cases n with
  | zero => omega
  | succ k =>
    exact prefix_obstruction happroach (hypersurface_equator (k+1) (Nat.succ_pos k))
      (equator_first_succ k) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])

end YauGap.Frequency
