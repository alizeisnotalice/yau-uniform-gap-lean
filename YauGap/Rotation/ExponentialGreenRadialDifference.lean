module

public import YauGap.Rotation.ExponentialGreenGlobalRadial

@[expose] public section

open MeasureTheory Set Real Filter
open scoped Topology

namespace YauGap.Rotation

noncomputable section

/-- The radial solution with source density `k - 1`, anchored at the equator.
Here the point source of the global Green solution is replaced by a bounded
radial density. -/
def greenDensityPotential (n : ℕ) (ω : ℝ) (k : ℝ → ℝ) : ℝ → ℝ :=
  greenFluxPrimitive n ω (fun l ↦ ∫ a in π..l, (1 - k a) * (ω * Real.sin a ^ n))

private theorem integrableOn_radialBackground (n : ℕ) (ω : ℝ) :
    IntegrableOn (fun a ↦ ω * Real.sin a ^ n) (Icc 0 π) :=
  (continuous_const.mul (Real.continuous_sin.pow n)).integrableOn_Icc

private theorem integrableOn_radialBackground_sub (n : ℕ) (ω : ℝ) {k : ℝ → ℝ}
    (hk : IntegrableOn (fun a ↦ k a * (ω * Real.sin a ^ n)) (Icc 0 π)) :
    IntegrableOn (fun a ↦ (1 - k a) * (ω * Real.sin a ^ n)) (Icc 0 π) := by
  simp only [sub_mul, one_mul]
  exact (integrableOn_radialBackground n ω).sub hk

/-- A normalized spherical radial density gives the radial weak equation
with the uniform background subtracted. -/
theorem greenDensityPotential_weak (n : ℕ) {ω : ℝ} {k φ : ℝ → ℝ} (hω : 0 < ω)
    (hk : IntegrableOn (fun a ↦ k a * (ω * Real.sin a ^ n)) (Icc 0 π))
    (hVolume : (∫ a in 0..π, ω * Real.sin a ^ n) = 1)
    (hMass : (∫ a in 0..π, k a * (ω * Real.sin a ^ n)) = 1)
    (hφ : AbsolutelyContinuousOnInterval φ 0 π) :
    (∫ a in Ioo 0 π, deriv (greenDensityPotential n ω k) a * (ω * Real.sin a ^ n) * deriv φ a) =
      ∫ a in 0..π, (k a - 1) * (ω * Real.sin a ^ n) * φ a := by
  let d := fun a : ℝ ↦ ω * Real.sin a ^ n
  have hd : IntervalIntegrable d volume 0 π :=
    (continuous_const.mul (Real.continuous_sin.pow n)).intervalIntegrable _ _
  have hk' : IntervalIntegrable (fun a ↦ k a * d a) volume 0 π := by
    apply IntegrableOn.intervalIntegrable
    simpa only [uIcc_of_le pi_pos.le, d] using hk
  have h := greenFluxPrimitive_tail_weak n hω (integrableOn_radialBackground_sub n ω hk) hφ
  have hz : (∫ a in 0..π, (1 - k a) * d a) = 0 := by
    simp only [sub_mul, one_mul]
    rw [intervalIntegral.integral_sub hd hk', hVolume, hMass, sub_self]
  change _ = φ 0 * (∫ a in 0..π, (1 - k a) * d a) -
    ∫ a in 0..π, (1 - k a) * d a * φ a at h
  rw [hz, mul_zero, zero_sub, ← intervalIntegral.integral_neg] at h
  refine h.trans (intervalIntegral.integral_congr fun a _ ↦ ?_)
  ring

/-- The two radial equations give precisely the localized Green difference.
Both global representatives here are equator-normalized, so their difference
has zero exterior constant. The assertion is made off the poles, where the
representatives are given by their radial primitives. -/
theorem greenFluxPrimitive_sub_density_eq_compact (n : ℕ) {ω t : ℝ} {k : ℝ → ℝ}
    (hω : 0 < ω) (ht : 0 < t) (htπ : t ≤ π / 2)
    (hk : IntegrableOn (fun a ↦ k a * (ω * Real.sin a ^ n)) (Icc 0 π))
    (hSupport : ∀ l ∈ Icc t π, k l = 0) :
    (Ioo 0 π).EqOn
      (fun l ↦ greenFluxPrimitive n ω (fun c ↦ ∫ a in π..c, ω * Real.sin a ^ n) l -
        greenDensityPotential n ω k l)
      (radialCompactGreen n ω t k) := by
  let d := fun a : ℝ ↦ ω * Real.sin a ^ n
  let h := fun a ↦ k a * d a
  let F := fun c ↦ ∫ a in π..c, d a
  let Q := fun c ↦ ∫ a in π..c, (1 - k a) * d a
  let K := radialCompactGreen n ω t k
  have htπ' : t < π := htπ.trans_lt (by linarith [pi_pos])
  have hOn : IntegrableOn h (Icc 0 t) := hk.mono_set (Icc_subset_Icc_right htπ'.le)
  have hInterval {u v : ℝ} (hu : u ∈ Icc 0 π) (hv : v ∈ Icc 0 π) :
      IntervalIntegrable h volume u v := by
    exact (hk.mono_set (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hF : ContinuousOn F (Ioo 0 π) :=
    ((continuous_const.mul (Real.continuous_sin.pow n)).intervalIntegrable 0 π
      |>.absolutelyContinuousOnInterval_intervalIntegral (c := π) right_mem_uIcc
      |>.continuousOn).mono (by rw [uIcc_of_le pi_pos.le]; exact Ioo_subset_Icc_self)
  have hQint : IntervalIntegrable (fun a ↦ (1 - k a) * d a) volume 0 π := by
    apply IntegrableOn.intervalIntegrable
    simpa only [uIcc_of_le pi_pos.le, d] using integrableOn_radialBackground_sub n ω hk
  have hQ : ContinuousOn Q (Ioo 0 π) :=
    (hQint.absolutelyContinuousOnInterval_intervalIntegral (c := π) right_mem_uIcc
      |>.continuousOn).mono (by rw [uIcc_of_le pi_pos.le]; exact Ioo_subset_Icc_self)
  have hDiff (l : ℝ) (hl : l ∈ Ioo 0 π) :
      HasDerivAt (fun a ↦ greenFluxPrimitive n ω F a - greenDensityPotential n ω k a)
        ((∫ a in π..l, h a) / d l) l := by
    have hh := (greenFluxPrimitive_hasDerivAt n hω hF hl).sub
      (greenFluxPrimitive_hasDerivAt n hω hQ hl)
    change HasDerivAt _ (F l / d l - Q l / d l) l at hh
    have hQ' : Q l = F l - (∫ a in π..l, h a) := by
      simp only [Q, sub_mul, one_mul]
      exact intervalIntegral.integral_sub
        ((continuous_const.mul (Real.continuous_sin.pow _)).intervalIntegrable _ _)
        (hInterval ⟨pi_pos.le, le_rfl⟩ ⟨hl.1.le, hl.2.le⟩)
    rwa [← sub_div, hQ', sub_sub_cancel] at hh
  have hTail (l : ℝ) (hl : l ∈ Icc t π) : (∫ a in l..π, h a) = 0 := by
    rw [← intervalIntegral.integral_zero (a := l) (b := π)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hl.2]
    intro a ha
    simp [h, hSupport a ⟨hl.1.trans ha.1, ha.2⟩]
  have hK (l : ℝ) (hl : l ∈ Ioo 0 π) :
      HasDerivAt K ((∫ a in π..l, h a) / d l) l := by
    rcases lt_trichotomy l t with hlt | rfl | htl
    · have hInt₁ := hInterval ⟨hl.1.le, hl.2.le⟩ ⟨ht.le, htπ'.le⟩
      have hInt₂ := hInterval ⟨ht.le, htπ'.le⟩ ⟨pi_pos.le, le_rfl⟩
      have hTail' := intervalIntegral.integral_add_adjacent_intervals hInt₁ hInt₂
      rw [hTail t ⟨le_rfl, htπ'.le⟩, add_zero] at hTail'
      rw [intervalIntegral.integral_symm l π, ← hTail', neg_div]
      exact radialCompactGreen_hasDerivAt n hω htπ hl.1 hlt hOn
    · rw [intervalIntegral.integral_symm l π, hTail l ⟨le_rfl, htπ'.le⟩, neg_zero, zero_div]
      exact radialCompactGreen_hasDerivAt_outerEdge n hω ht htπ hOn
    · rw [intervalIntegral.integral_symm l π, hTail l ⟨htl.le, hl.2.le⟩, neg_zero, zero_div]
      apply (hasDerivAt_const l (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds htl] with a ha
      exact radialCompactGreen_outer n ω t k (le_of_lt ha)
  have he : π / 2 ∈ Ioo (0 : ℝ) π := ⟨pi_div_two_pos, by linarith [pi_pos]⟩
  apply isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo (0 : ℝ) π).isPreconnected
    (fun l hl ↦ (hDiff l hl).differentiableAt.differentiableWithinAt)
    (fun l hl ↦ (hK l hl).differentiableAt.differentiableWithinAt)
    (fun l hl ↦ (hDiff l hl).deriv.trans (hK l hl).deriv.symm) he
  simp [greenFluxPrimitive, greenDensityPotential, he, K, radialCompactGreen_outer n ω t k htπ]

end

end YauGap.Rotation
