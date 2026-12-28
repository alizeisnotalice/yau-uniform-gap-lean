module

public import YauGap.Frequency.Band
public import YauGap.Frequency.Robin
public import YauGap.FirstEigenvalue

/-! # Actual tail form of the normal frequency selection lemma

The low-frequency projection is nonzero eventually, not necessarily at the
first finitely many surfaces of the approaching sequence. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace YauGap.Frequency

open Geometry Resolvent Intrinsic YauGap.Normal

variable {n : ℕ}

theorem reflection_probability (M : Set (E (n+2))) (hM : Hypersurface M)
    {u z : E (n+2) → ℝ} (hu : ContDiff ℝ ∞ u) (hz : ContDiff ℝ ∞ z)
    (t : ℝ) (hval : surfaceL2 hM z hz.continuous = fullP hM t (surfaceL2 hM u hu.continuous)) :
    (∫ x, (2*z x-u x)^2 ∂probability M) =
      ‖reflection hM t (surfaceL2 hM u hu.continuous)‖^2 / area M := by
  let f (x : E (n+2)) := 2*z x-u x
  have hf : Continuous f := (continuous_const.mul hz.continuous).sub hu.continuous
  have he : surfaceL2 hM f hf = reflection hM t (surfaceL2 hM u hu.continuous) := by
    have hc : Continuous (fun x => (2:ℝ)*z x) := continuous_const.mul hz.continuous
    have H := surfaceL2_sub hM hc hu.continuous
    change surfaceL2 hM f hf = surfaceL2 hM (fun x => (2:ℝ)*z x) hc -
      surfaceL2 hM u hu.continuous at H
    rw [H, surfaceL2_mul hM hz.continuous, hval]
    rfl
  change (∫ x, (f x)^2 ∂areaProbability M) = _
  rw [integral_areaProbability hM, ← he, surfaceL2_norm_sq hM hf]
  rfl

theorem selected_of_normal_data (hn : 0 < n) (M : ℕ → Set (E (n+2)))
    (hM : ∀ i, Hypersurface (M i))
    (s : ℕ → ℝ) (u v : ℕ → E (n+2) → ℝ)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (hs : ∀ i, 0 < s i)
    (hav : ∀ i, (∫ x, u i x ∂areaProbability (M i)) = 0 ∧
      (∫ x, (u i x)^2 ∂areaProbability (M i)) = 1)
    (hcut : ∀ i j, j ∉ bandIndices (hM i) (3*(n:ℝ)/4) →
      graphCoefficient (hM i) (smoothGraphVector (hM i) (u i) (hu i)) j = 0)
    (hlap : ∀ i, Green.IsLaplacian (M i) (u i) (fun x => -(v i x + (n:ℝ)/2*u i x)))
    (hB : Tendsto (fun i => (dirichletEnergy (M i) (u i) -
        (n:ℝ)/2 * surfaceMass (M i) (u i)) / area (M i)) atTop (𝓝 0))
    (hRef : Tendsto (fun i => ‖reflection (hM i) (s i * area (M i))
        (surfaceL2 (hM i) (u i) (hu i).continuous)‖^2 / area (M i)) atTop (𝓝 0))
    (hRes : Tendsto (fun i => ∫ x, (v i x)^2 ∂areaProbability (M i)) atTop (𝓝 0)) :
    Selected M := by
  choose z hz hval using fun i =>
    fullP_smooth (hM i) hn (mul_pos (hs i) (area_pos (hM i))) (hu i)
  refine ⟨s,u,v,z,fun i => ⟨hs i,hu i,hv i,hz i,(hav i).1,(hav i).2,
    inBand_of_cutoff (hM i) hn (hu i) (hcut i),
    laplacian_iff.mpr (hlap i), robin_of_fullP (hM i) (hs i) (hu i) (hz i) (hval i)⟩,
    hB.congr (fun i => (defect_pairing (hM i) (hu i) (hv i) (hlap i)).symm),
    hRef.congr (fun i => (reflection_probability (M i) (hM i) (hu i) (hz i)
      (s i * area (M i)) (hval i)).symm), hRes⟩

/-- Lemma 2.1 with an explicit finite-tail quantifier, sufficient for all
subsequent sequential limits. No artificial nonempty band at early indices. -/
theorem selection_tail (hn : 2 ≤ n) (M : ℕ → Set (E (n+2)))
    (hM : ∀ i, Hypersurface (M i))
    (l : ℕ → ℝ) (hl : ∀ i, IsLeast (positiveSpectrum (M i)) (l i))
    (hlim : Tendsto l atTop (𝓝 ((n:ℝ)/2))) :
    ∃ N : ℕ, Selected (fun i => M (i+N)) := by
  have hn' : 0 < n := by omega
  have hlim' : Tendsto (fun i => firstRayleighValue (M i)) atTop (𝓝 ((n:ℝ)/2)) :=
    hlim.congr fun i => (hl i).unique (firstRayleighValue_isLeast (hM i) hn')
  obtain ⟨N,s,u,v,hu,hv,hs,hav,hcut,hlap,hB,hRef,hRes⟩ :=
    normal_frequency_selection_tail hM hn' hlim'
  exact ⟨N,selected_of_normal_data hn' (fun i => M (i+N)) (fun i => hM (i+N))
    s u v hu hv hs hav hcut hlap hB hRef hRes⟩

end YauGap.Frequency
