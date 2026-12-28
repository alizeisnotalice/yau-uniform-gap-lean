module

public import YauGap.Hodge.GlobalTangentialApprox
public import YauGap.Hodge.PhysicalHodgeApprox

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Limit YauGap.Separation YauGap.Harmonic YauGap.Resolvent

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n→Bool}

/-- A uniform budget depending only on the original physical form bounds
and the dimension. This bound is obtained only after the fixed-surface
limit, not from the collar size or a global intrinsic trace estimate. -/
def actualTangentialApproxBudget (n : ℕ) (C : ℝ) : ℝ :=
  (3+((n:ℝ)/4+n)+((n:ℝ)+4))*(C+1)+Real.sqrt (C+1)+1

/-- Recover the exact inputs of the physical Hodge approximation receiver
from actual smooth chamber branches and physical energy bounds. -/
theorem exists_globalTangentialSmoothApprox_physical (hM : Hypersurface M)
    (hc : GlobalSides (wall M) c) (V : Bool→LocalAmbient n→LocalAmbient n)
    (hV : ∀ s,ContDiff ℝ ∞ (V s))
    (hCommon : ∀ y∈M,surfaceTangent M y (radialTangentField (V false) y)=
      surfaceTangent M y (radialTangentField (V true) y))
    {κ σ C : ℝ} (hκ : 0<κ) (hσ : 0<σ) (hC : 0≤C)
    (hTraceBound : κ*‖surfaceTangentFieldL2 hM (V false) (hV false)‖^2≤C)
    (hValueBound : σ*(∫ y,‖glueSphereRegions M c (fun s=>radialTangentField (V s)) y‖^2 ∂sphereVolume n)≤C)
    (hExteriorBound : σ*(∫ y,glueSphereRegions M c (fun s=>exteriorEnergy (V s)) y ∂sphereVolume n)≤C) :
    ∃ (A : ℕ→LocalAmbient n→LocalAmbient n) (hA : ∀ j,ContDiff ℝ ∞ (A j)) (ζ : Lp (LocalAmbient n) 2 (sphereVolume n)),
      (ζ : LocalAmbient n→LocalAmbient n)=ᵐ[sphereVolume n]
        glueSphereRegions M c (fun s=>radialTangentField (V s)) ∧
      (∀ j,surfaceTangentFieldL2 hM (A j) (hA j)=surfaceTangentFieldL2 hM (V false) (hV false)) ∧
      Tendsto (fun j=>oneFormValueL2 n (oneFormJetL2 (A j) (hA j))) atTop (𝓝 ζ) ∧
      (∀ᶠ j in atTop,physicalHodgeBudget hM κ σ (hA j)≤actualTangentialApproxBudget n C) ∧
      (∀ᶠ j in atTop,Real.sqrt (σ*(∫ y,exteriorEnergy (A j) y ∂sphereVolume n))≤actualTangentialApproxBudget n C) ∧
      (∀ᶠ j in atTop,Real.sqrt σ*‖oneFormValueL2 n (oneFormJetL2 (A j) (hA j))‖≤actualTangentialApproxBudget n C) := by
  obtain ⟨A,hA,ζ,hζ,hTrace,hValue,hExterior⟩ := exists_globalTangentialSmoothApprox hM hc V hV hCommon
  let K := actualTangentialApproxBudget n C
  let U j := oneFormValueL2 n (oneFormJetL2 (A j) (hA j))
  have hζNorm : ‖ζ‖^2=∫ y,‖glueSphereRegions M c (fun s=>radialTangentField (V s)) y‖^2 ∂sphereVolume n := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hζ] with y hy
    rw [real_inner_self_eq_norm_sq,hy]
  have hVlim := (hValue.norm.pow 2).const_mul σ
  have hVb : ∀ᶠ j in atTop,σ*‖U j‖^2≤C+1 := by
    have hh : σ*‖ζ‖^2<C+1 := by rw [hζNorm]; linarith
    exact (hVlim.eventually (gt_mem_nhds hh)).mono fun _ h=>h.le
  have hE := hExterior.const_mul σ
  have hEb : ∀ᶠ j in atTop,σ*(∫ y,exteriorEnergy (A j) y ∂sphereVolume n)≤C+1 := by
    have hh : σ*(∫ y,glueSphereRegions M c (fun s=>exteriorEnergy (V s)) y ∂sphereVolume n)<C+1 := by linarith
    exact (hE.eventually (gt_mem_nhds hh)).mono fun _ h=>h.le
  have hK : Real.sqrt (C+1)≤K := by
    dsimp [K,actualTangentialApproxBudget]
    nlinarith only [mul_nonneg (show 0≤3+((n:ℝ)/4+n)+((n:ℝ)+4) by positivity) (show 0≤C+1 by positivity)]
  refine ⟨A,hA,ζ,hζ,hTrace,hValue,?_,?_,?_⟩
  · filter_upwards [hVb,hEb] with j hVj hEj
    unfold physicalHodgeBudget actualTangentialApproxBudget
    rw [hTrace j]
    have h1 := mul_le_mul_of_nonneg_left hTraceBound (show 0≤(3:ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hVj (show 0≤(n:ℝ)/4+n by positivity)
    have h3 := mul_le_mul_of_nonneg_left hEj (show 0≤(n:ℝ)+4 by positivity)
    change σ*‖oneFormValueL2 n (oneFormJetL2 (A j) (hA j))‖^2≤C+1 at hVj
    nlinarith only [h1,h2,h3,Real.sqrt_nonneg (C+1)]
  · filter_upwards [hEb] with j hj
    exact (Real.sqrt_le_sqrt hj).trans hK
  · filter_upwards [hVb] with j hj
    have hBound : Real.sqrt σ*‖U j‖≤Real.sqrt (C+1) := by
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rw [mul_pow,Real.sq_sqrt hσ.le,Real.sq_sqrt (by linarith)]
      exact hj
    exact hBound.trans hK

end YauGap.Hodge
