module

public import YauGap.Hodge.ZonalPowers
public import YauGap.Hodge.SphereScalar

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

theorem continuous_roundLaplacian {f : LocalAmbient n → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (roundLaplacian f) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  exact continuousAt_sphereDivergence_of_contDiffAt
    ((contDiffAt_sphereProjectedGradient_of_contDiffAt hf.contDiffAt).of_le (by simp))

/-- The Laplacian on the unit sphere, acting on ambient smooth representatives. -/
def roundLaplaceLinear (n : ℕ) : SmoothSphereTests n →ₗ[ℝ] C(RoundSphere n, ℝ) where
  toFun f := roundRestrict (roundLaplacian f.val) (continuous_roundLaplacian f.property)
  map_add' := by
    intro f g
    apply ContinuousMap.ext
    intro q
    change roundLaplacian (fun x => f.val x + g.val x) q.val =
      roundLaplacian f.val q.val + roundLaplacian g.val q.val
    simpa only [one_mul] using roundLaplacian_add_mul f.property g.property 1 q.val
  map_smul' := by
    intro k f
    apply ContinuousMap.ext
    intro q
    exact roundLaplacian_mul_const f.property k q.val

theorem roundAverage_roundLaplaceLinear (f : SmoothSphereTests n) :
    roundAverage n (roundLaplaceLinear n f) = 0 := by
  have hDiff : ContDiff ℝ ∞ (roundGradient f.val) :=
    contDiff_iff_contDiffAt.mpr fun q =>
      contDiffAt_sphereProjectedGradient_of_contDiffAt (ContDiff.contDiffAt f.property)
  have hSt := integral_sphereDivergence_eq_zero hDiff
    (fun q hq => inner_sphereProjectedGradient_position hq)
  have hVol : sphereVolume n = (μHE[n + 1] : Measure (LocalAmbient n)).restrict (sphere 0 1) := by
    have hMap := map_roundVolume n
    rw [roundVolume, map_comap_subtypeVal isClosed_sphere.measurableSet] at hMap
    exact hMap.symm
  rw [roundAverage_apply]
  change (∫ q, roundRestrict (roundLaplacian f.val) (continuous_roundLaplacian f.property) q
    ∂roundVolume n) / (roundVolume n).real univ = 0
  rw [integral_roundRestrict, hVol]
  change (∫ q in sphere 0 1, sphereDivergence (roundGradient f.val) q ∂μHE[n + 1]) /
    (roundVolume n).real univ = 0
  rw [hSt, zero_div]

theorem centerRoundMap_roundLaplaceLinear (f : SmoothSphereTests n) :
    centerRoundMap n (roundLaplaceLinear n f) = roundLaplaceLinear n f := by
  apply ContinuousMap.ext
  intro q
  rw [centerRoundMap_apply, roundAverage_roundLaplaceLinear, sub_zero]

private def zonalTest (u : LocalAmbient n) : SmoothSphereTests n :=
  ⟨fun q => ⟪u, q⟫_ℝ, by
    change ContDiff ℝ ∞ (innerSL ℝ u)
    exact (innerSL ℝ u).contDiff⟩

private def zonalPowerTest (u : LocalAmbient n) (k : ℕ) : SmoothSphereTests n :=
  ⟨fun q => ⟪u, q⟫_ℝ ^ k, by
    change ContDiff ℝ ∞ (fun q => (innerSL ℝ u) q ^ k)
    exact (innerSL ℝ u).contDiff.pow k⟩

private theorem zonalLinear_laplace_one (u : LocalAmbient n) :
    roundLaplaceLinear n (zonalTest u) =
      (-((n : ℝ) + 1)) • zonalLinear n u := by
  apply ContinuousMap.ext
  intro q
  change roundLaplacian (fun y => ⟪u, y⟫_ℝ) q.val = -((n : ℝ) + 1) * ⟪u, q.val⟫_ℝ
  exact roundLaplacian_zonal_one u (by simpa only [mem_sphere, dist_zero_right] using q.property)

private theorem zonalLinear_laplace_pow (u : LocalAmbient n) (k : ℕ) :
    roundLaplaceLinear n (zonalPowerTest u (k + 2)) =
      (((k : ℝ) + 2) * ((k : ℝ) + 1) * ‖u‖ ^ 2) • zonalLinear n u ^ k -
        (((k : ℝ) + 2) * ((k : ℝ) + n + 2)) • zonalLinear n u ^ (k + 2) := by
  apply ContinuousMap.ext
  intro q
  change roundLaplacian (fun y => ⟪u, y⟫_ℝ ^ (k + 2)) q.val = _
  exact roundLaplacian_zonal_pow u k (by simpa only [mem_sphere, dist_zero_right] using q.property)

/-- Every centered power of a spherical linear coordinate is an exact Laplacian
of a smooth function, by the triangular zonal formula. -/
theorem centerRoundMap_zonal_pow_mem_laplaceRange (u : LocalAmbient n) (k : ℕ) :
    centerRoundMap n (zonalLinear n u ^ k) ∈ (roundLaplaceLinear n).range := by
  induction k using Nat.twoStepInduction with
  | zero =>
    have hZero : centerRoundMap n (zonalLinear n u ^ 0) = 0 := by
      apply ContinuousMap.ext
      intro q
      rw [pow_zero, centerRoundMap_apply, roundAverage_one]
      change (1 : ℝ) - 1 = 0
      exact sub_self _
    rw [hZero]
    exact Submodule.zero_mem _
  | one =>
    have h := congrArg (centerRoundMap n) (zonalLinear_laplace_one u)
    rw [centerRoundMap_roundLaplaceLinear, map_smul] at h
    rw [pow_one]
    have hInv : -((n : ℝ) + 1) ≠ 0 := neg_ne_zero.mpr (by positivity)
    refine ⟨(-((n : ℝ) + 1))⁻¹ • (zonalTest u), ?_⟩
    rw [map_smul, h, inv_smul_smul₀ hInv]
  | more k hk _ =>
    rcases hk with ⟨f, hf⟩
    let a : ℝ := ((k : ℝ) + 2) * ((k : ℝ) + 1) * ‖u‖ ^ 2
    let b : ℝ := ((k : ℝ) + 2) * ((k : ℝ) + n + 2)
    have hb : b ≠ 0 := by dsimp [b]; positivity
    let z : SmoothSphereTests n := (zonalPowerTest u (k + 2))
    have h := congrArg (centerRoundMap n) (zonalLinear_laplace_pow u k)
    rw [centerRoundMap_roundLaplaceLinear, map_sub, map_smul, map_smul, ← hf] at h
    change roundLaplaceLinear n z =
      a • roundLaplaceLinear n f - b • centerRoundMap n (zonalLinear n u ^ (k + 2)) at h
    refine ⟨b⁻¹ • (a • f - z), ?_⟩
    rw [map_smul, map_sub, map_smul, h, sub_sub_cancel, inv_smul_smul₀ hb]

/-- Every spherical linear-coordinate polynomial becomes a smooth Laplacian
after subtracting its volume average. -/
theorem centerRoundMap_mem_laplaceRange {g : C(RoundSphere n, ℝ)}
    (hg : g ∈ powerSpan (zonalLinear n).range) :
    centerRoundMap n g ∈ (roundLaplaceLinear n).range := by
  have hMap : powerSpan (zonalLinear n).range ≤
      (roundLaplaceLinear n).range.comap (centerRoundMap n).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨f, k⟩, rfl⟩
    obtain ⟨u, hu⟩ := f.property
    change centerRoundMap n ((f : C(RoundSphere n, ℝ)) ^ k) ∈ (roundLaplaceLinear n).range
    rw [← hu]
    exact centerRoundMap_zonal_pow_mem_laplaceRange u k
  exact hMap hg

/-- Uniform approximation of continuous zero-mean loads by Laplacians of smooth
functions, with no elliptic regularity input. -/
theorem exists_laplace_approximants (g : C(RoundSphere n, ℝ)) (hg : roundAverage n g = 0) :
    ∃ f : ℕ → SmoothSphereTests n,
      Tendsto (fun j => roundLaplaceLinear n (f j)) atTop (𝓝 g) := by
  have hm : g ∈ closure (powerSpan (zonalLinear n).range : Set C(RoundSphere n, ℝ)) := by
    change g ∈ (powerSpan (zonalLinear n).range).topologicalClosure
    rw [zonalLinear_powerSpan_dense]
    exact Submodule.mem_top
  obtain ⟨v, hv, hLim⟩ := mem_closure_iff_seq_limit.mp hm
  have hRange (j : ℕ) : ∃ f : SmoothSphereTests n,
      roundLaplaceLinear n f = centerRoundMap n (v j) := centerRoundMap_mem_laplaceRange (hv j)
  choose f hf using hRange
  have hC : centerRoundMap n g = g := by
    apply ContinuousMap.ext
    intro q
    rw [centerRoundMap_apply, hg, sub_zero]
  have ht := ((centerRoundMap n).continuous.tendsto g).comp hLim
  rw [hC] at ht
  exact ⟨f, ht.congr fun j => (hf j).symm⟩

end

end YauGap.Hodge
