module

public import YauGap.Normalization.SurfaceBudget
public import YauGap.Normalization.Selection

/-! # Weighted selection with the actual surface costs. -/

@[expose] public noncomputable section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology ENNReal
open Filter MeasureTheory Set

namespace YauGap.Normalization

open Intrinsic Resolvent

variable {n : ℕ} {M : Set (E (n+2))}

/-- The exact cost divided by the squared-mass weight; zero-weight bins may
be discarded. The summands are the actual intrinsic and normal expressions. -/
def surfaceSelectedCost (hM : Hypersurface M) (s : ℝ) {u : E (n+2) → ℝ}
    (hu : ContDiff ℝ ∞ u) {L : ℕ} (hL : 0 < L) (j : ℤ) : ℝ≥0∞ :=
  let q := amplitudeWeight (areaProbability M) u j
  if 0 < q then ENNReal.ofReal (surfaceMaskCost hM s hu hL j / q) else 0

theorem weighted_surfaceSelectedCost_le (hM : Hypersurface M) (hn : 0 < n)
    (s : ℝ) {u : E (n+2) → ℝ} (hu : ContDiff ℝ ∞ u)
    {L : ℕ} (hL : 0 < L) (j : ℤ) :
    ENNReal.ofReal (amplitudeWeight (areaProbability M) u j) *
      surfaceSelectedCost hM s hu hL j ≤ ENNReal.ofReal (surfaceMaskCost hM s hu hL j) := by
  let q := amplitudeWeight (areaProbability M) u j
  unfold surfaceSelectedCost
  dsimp only
  split
  · rename_i hq
    rw [← ENNReal.ofReal_mul (le_of_lt hq)]
    have he : q * (surfaceMaskCost hM s hu hL j / q) = surfaceMaskCost hM s hu hL j := by
      field_simp [show q ≠ 0 from hq.ne']
    exact ENNReal.ofReal_le_ofReal he.le
  · simp

theorem tsum_weighted_surfaceSelectedCost_le (hM : Hypersurface M) (hn : 0 < n)
    {s : ℝ} (hs : 0 < s) {u r : E (n+2) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hr : Continuous r) (hLap : Green.IsLaplacian M u (fun x => -(r x+(n:ℝ)/2*u x)))
    (h₂ : (∫ x, (u x)^2 ∂areaProbability M) = 1)
    {L : ℕ} (hL : 0 < L) {D : ℝ} (hD : 0 ≤ D) (hχ : ∀ y, |deriv amplitudeBump y| ≤ D) :
    let K := (6*D^2/(Real.log 2)^2)/(L:ℝ)
    (∑' j, ENNReal.ofReal (amplitudeWeight (areaProbability M) u j) *
      surfaceSelectedCost hM s hu hL j) ≤
      ENNReal.ofReal (12*(L:ℝ)*Real.sqrt (surfaceMass M r/area M) +
      (2*(dirichletEnergy M u/area M)+16)*K +
      ((n:ℝ)/2+1)*(12*(L:ℝ)*(∫ x, |u x| ∂areaProbability M)^2) +
      6*(L:ℝ)*Real.sqrt (reflectionMass hM s u hu.continuous)) := by
  dsimp only
  refine (tsum_le_tsum (weighted_surfaceSelectedCost_le hM hn s hu hL)).trans ?_
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro F
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => surfaceMaskCost_nonneg hM hn s hu hL j)]
  exact ENNReal.ofReal_le_ofReal (sum_surfaceMaskCost_le hM hs hu hr hLap h₂ hL F hD hχ)

/-- Fixed-width weighted budget along an actual surface sequence whose
intrinsic residual, mean absolute trace, and normal residual tend to zero. -/
theorem eventual_surfaceSelectedCost_budget
    (hn : 0 < n) (M : ℕ → Set (E (n+2))) (hM : ∀ i, Hypersurface (M i))
    (s : ℕ → ℝ) (hs : ∀ i, 0 < s i)
    (u r : ℕ → E (n+2) → ℝ) (hu : ∀ i, ContDiff ℝ ∞ (u i))
    (hr : ∀ i, Continuous (r i)) (hLap : ∀ i, Green.IsLaplacian (M i) (u i)
      (fun x => -(r i x+(n:ℝ)/2*u i x)))
    (h₂ : ∀ i, (∫ x, (u i x)^2 ∂areaProbability (M i)) = 1)
    {E₀ : ℝ} (hE : 0 ≤ E₀) (hEbd : ∀ i, dirichletEnergy (M i) (u i)/area (M i) ≤ E₀)
    (hres : Tendsto (fun i => Real.sqrt (surfaceMass (M i) (r i)/area (M i))) atTop (𝓝 0))
    (hmean : Tendsto (fun i => ∫ x, |u i x| ∂areaProbability (M i)) atTop (𝓝 0))
    (hnormal : Tendsto (fun i => Real.sqrt (reflectionMass (hM i) (s i) (u i) (hu i).continuous))
      atTop (𝓝 0)) :
    ∃ C > 0, ∀ L : ℕ, ∀ hL : 0 < L, ∀ᶠ i in atTop,
      (∑' j, ENNReal.ofReal (amplitudeWeight (areaProbability (M i)) (u i) j) *
        surfaceSelectedCost (hM i) (s i) (hu i) hL j) ≤ ENNReal.ofReal (C/(L:ℝ)) := by
  obtain ⟨D,hD,hχ⟩ := exists_amplitudeBump_deriv_bound
  let A := 6*D^2/(Real.log 2)^2
  let C := (2*E₀+16)*A+1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨C, by dsimp [C]; positivity, fun L hL => ?_⟩
  let d (i : ℕ) := Real.sqrt (surfaceMass (M i) (r i)/area (M i))
  let c (i : ℕ) := ∫ x, |u i x| ∂areaProbability (M i)
  let z (i : ℕ) := Real.sqrt (reflectionMass (hM i) (s i) (u i) (hu i).continuous)
  let e (i : ℕ) := 12*(L:ℝ)*d i + ((n:ℝ)/2+1)*(12*(L:ℝ)*(c i)^2) + 6*(L:ℝ)*z i
  have he : Tendsto e atTop (𝓝 0) := by
    have ht := (((hres.const_mul (12*(L:ℝ))).add
      (((hmean.pow 2).const_mul (12*(L:ℝ))).const_mul ((n:ℝ)/2+1))).add
      (hnormal.const_mul (6*(L:ℝ))))
    simpa [e,d,c,z] using ht
  filter_upwards [he.eventually_lt_const (show 0 < (1:ℝ)/(L:ℝ) by positivity)] with i hi
  refine (tsum_weighted_surfaceSelectedCost_le (hM i) hn (hs i) (hu i) (hr i) (hLap i)
    (h₂ i) hL hD hχ).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hbound := mul_le_mul_of_nonneg_right
    (show 2*(dirichletEnergy (M i) (u i)/area (M i))+16 ≤ 2*E₀+16 by linarith [hEbd i])
    (show 0 ≤ A/(L:ℝ) by positivity)
  change 12*(L:ℝ)*d i + (2*(dirichletEnergy (M i) (u i)/area (M i))+16)*(A/(L:ℝ)) +
    ((n:ℝ)/2+1)*(12*(L:ℝ)*(c i)^2) + 6*(L:ℝ)*z i ≤ C/(L:ℝ)
  calc
    _ ≤ e i + (2*E₀+16)*(A/(L:ℝ)) := by dsimp [e]; linarith
    _ ≤ C/(L:ℝ) := by dsimp [C]; rw [add_div, mul_div_assoc]; linarith

end YauGap.Normalization
