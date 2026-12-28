module

public import YauGap.Spectral.BesselTraceAtlasSum
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

open Complex Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace SchwartzMap Topology

namespace YauGap.Spectral

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- A smooth ambient function on the sphere has compactly supported
smooth coordinate representatives after applying the actual finite
partition. The patch cutoff is chosen inside the smooth hemisphere. -/
theorem bessel_trace_smooth_atlas_data (s : Finset (BesselTraceSphere F))
    (hCover : (univ : Set (BesselTraceSphere F)) ⊆ ⋃ x ∈ s, ball x (1 / 4))
    (f : F → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ g : ∀ j : s, 𝓢(((ℝ ∙ (j.val : F))ᗮ : Submodule ℝ F), ℂ),
      ∀ (j : s) (z : BesselTraceDisk j.val),
        besselTraceAtlasWeight s j (besselTraceAtlasMap j.val z) *
            f (besselTraceAtlasMap j.val z : F) = (g j z).re := by
  classical
  let D (y : F) := ∑ i : s, besselTraceAtlasBump i.val y
  have hD : ContDiff ℝ ∞ D := ContDiff.sum fun i _ => (besselTraceAtlasBump i.val).contDiff
  have hDpos (y : BesselTraceSphere F) : 0 < D (y : F) := by
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp (hCover (mem_univ y))
    let i : s := ⟨x,hx⟩
    have hp : 0 < besselTraceAtlasBump i.val (y : F) :=
      (besselTraceAtlasBump i.val).pos_of_mem_ball hy
    exact hp.trans_le (Finset.single_le_sum (f := fun j : s => besselTraceAtlasBump j.val (y : F))
      (fun j _ => (besselTraceAtlasBump j.val).nonneg) (Finset.mem_univ i))
  have hLocal (j : s) :
      ∃ g : 𝓢(((ℝ ∙ (j.val : F))ᗮ : Submodule ℝ F), ℂ), ∀ z : BesselTraceDisk j.val,
        besselTraceAtlasWeight s j (besselTraceAtlasMap j.val z) *
            f (besselTraceAtlasMap j.val z : F) = (g z).re := by
    let x : F := j.val
    let T := ((ℝ ∙ x)ᗮ : Submodule ℝ F)
    let ψ := Sampling.sphereVolumeChart x
    let θ : ContDiffBump (0 : T) := ⟨1/4, 3/8, by norm_num, by norm_num⟩
    let v (y : F) := (besselTraceAtlasBump j.val y / D y) * f y
    let G (z : T) := θ z * v (ψ z)
    have hx : ‖x‖ = 1 := by simpa only [x, mem_sphere, dist_zero_right] using j.val.property
    have hψ (z : T) (hz : ‖z‖ < 1/2) : ContDiffAt ℝ ∞ ψ z := by
      have hRad : ContDiff ℝ ∞ (fun t : T => 1 - ‖t‖^2) := contDiff_const.sub (contDiff_norm_sq ℝ)
      have hPos : 0 < 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
      exact ((hRad.contDiffAt.sqrt hPos.ne').smul contDiffAt_const).add
        T.subtypeL.contDiff.contDiffAt
    have hG : ContDiff ℝ ∞ G := by
      apply contDiff_iff_contDiffAt.mpr
      intro z
      by_cases hz : ‖z‖ < 1/2
      · have hzS : ψ z ∈ sphere (0 : F) 1 := by
          rw [mem_sphere, dist_zero_right]
          exact Sampling.norm_sphereVolumeChart_eq_one x hx z (by linarith)
        have hNz : D (ψ z) ≠ 0 := (hDpos ⟨ψ z,hzS⟩).ne'
        have hv : ContDiffAt ℝ ∞ v (ψ z) :=
          (((besselTraceAtlasBump j.val).contDiff.contDiffAt).div hD.contDiffAt hNz).mul
            hf.contDiffAt
        exact θ.contDiff.contDiffAt.mul (hv.comp z (hψ z hz))
      · have hNz : θ.rOut < ‖z‖ :=
          (by norm_num : (3/8 : ℝ) < 1/2).trans_le (le_of_not_gt hz)
        have hClose : ∀ᶠ z' in 𝓝 z, θ.rOut < ‖z'‖ :=
          (isOpen_lt continuous_const continuous_norm).mem_nhds hNz
        refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hClose] with z' hz'
        change θ z' * v (ψ z') = 0
        rw [θ.zero_of_le_dist (by simpa only [dist_zero_right] using hz'.le), zero_mul]
    let Gc (z : T) := (G z : ℂ)
    have hGc : ContDiff ℝ ∞ Gc := Complex.ofRealCLM.contDiff.comp hG
    have hGcs : HasCompactSupport Gc := by
      have h : IsCompact (tsupport θ) := θ.hasCompactSupport
      apply h.of_isClosed_subset isClosed_closure
      apply closure_mono
      intro z hz
      by_contra hθ
      have hzθ : θ z = 0 := notMem_support.mp hθ
      exact hz (by simp only [Gc, G, hzθ, zero_mul, Complex.ofReal_zero])
    refine ⟨hGcs.toSchwartzMap hGc, fun z => ?_⟩
    have hz : (z : T) ∈ closedBall 0 θ.rIn := z.property
    have hθ := θ.one_of_mem_closedBall hz
    change besselTraceAtlasWeight s j (besselTraceAtlasMap j.val z) *
      f (besselTraceAtlasMap j.val z : F) = (Complex.ofReal (G z)).re
    rw [Complex.ofReal_re]
    change _ = θ z * v (ψ z)
    rw [hθ, one_mul]
    rfl
  choose g hg using hLocal
  exact ⟨g, hg⟩

end YauGap.Spectral
