module

public import YauGap.Normal.Probability
public import YauGap.Spectral.NormalChainSurfaceChoose

/-! # Normal frequency selection on the tail of an approaching sequence

The cut at 3n/4 is applied only once the projected norm is nonzero.
The same tail is used for all three limits. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ContDiff

namespace YauGap.Normal

open Geometry Resolvent Intrinsic

variable {n : ℕ} {M : ℕ → Set (E (n+2))}

theorem normal_frequency_selection_tail (hM : ∀ i, Hypersurface (M i)) (hn : 0 < n)
    (hlim : Tendsto (fun i => firstRayleighValue (M i)) atTop (𝓝 ((n:ℝ)/2))) :
    ∃ N : ℕ, ∃ s : ℕ → ℝ, ∃ u v : ℕ → E (n+2) → ℝ,
      ∃ hu : ∀ i, ContDiff ℝ ∞ (u i),
      (∀ i, ContDiff ℝ ∞ (v i)) ∧
      (∀ i, 0 < s i) ∧
      (∀ i, (∫ x, u i x ∂areaProbability (M (i+N))) = 0 ∧
        (∫ x, (u i x)^2 ∂areaProbability (M (i+N))) = 1) ∧
      (∀ i j, j ∉ bandIndices (hM (i+N)) (3*(n:ℝ)/4) →
        graphCoefficient (hM (i+N)) (smoothGraphVector (hM (i+N)) (u i) (hu i)) j = 0) ∧
      (∀ i, Green.IsLaplacian (M (i+N)) (u i) (fun x => -(v i x + (n:ℝ)/2 * u i x))) ∧
      Tendsto (fun i => (dirichletEnergy (M (i+N)) (u i) -
        (n:ℝ)/2 * surfaceMass (M (i+N)) (u i)) / area (M (i+N))) atTop (𝓝 0) ∧
      Tendsto (fun i => ‖reflection (hM (i+N)) (s i * area (M (i+N)))
        (surfaceL2 (hM (i+N)) (u i) (hu i).continuous)‖^2 /
        area (M (i+N))) atTop (𝓝 0) ∧
      Tendsto (fun i => ∫ x, (v i x)^2 ∂areaProbability (M (i+N))) atTop (𝓝 0) := by
  obtain ⟨w,hw,hwB⟩ := first_unit_sequence hn hM hlim
  obtain ⟨p,r,g,q,_,_,hpair,hB,_,hP⟩ :=
    Spectral.normal_chain_choose_hypersurfaces hn M hM w hw hwB
  have hr (i) := (hpair i).1
  have hgB : Tendsto (fun i => B (hM i) (g i) (g i)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
      (fun i => B_nonneg (hM i) hn _) (fun i => le_add_of_nonneg_right (B_nonneg (hM i) hn _))
  choose f hf hmean hmass hdef hloc using fun i =>
    probability_lift (hM i) (g i) (hpair i).2.1 (inv_pos.mpr (hr i))
  have hP2 := hP.pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at hP2
  obtain ⟨k,s,u,v,hu,hv,hs,hav,hcut,hlap,hB',hP',hv'⟩ :=
    exists_normalized_cutoff_sequence hM hn r hr (fun i => reflection (hM i) (r i)⁻¹)
      (fun i => reflection_contract (hM i) (inv_pos.mpr (hr i)))
      f hf hmean hmass (hgB.congr fun i => (hdef i).symm) (hP2.congr fun i => (hloc i).symm)
  refine ⟨k,s,u,v,hu,hv,fun i => (hs i).1,hav,hcut,hlap,hB',hP'.congr ?_,hv'⟩
  intro i
  rw [show s i * area (M (i+k)) = (r (i+k))⁻¹ from
    eq_inv_of_mul_eq_one_left (hs i).2]

end YauGap.Normal
