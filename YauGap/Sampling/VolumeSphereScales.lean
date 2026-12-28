module

public import YauGap.Sampling.VolumeCover

@[expose] public section

namespace YauGap.Sampling

/-- A single countable radius list includes both the large ball for
Hölder and every annulus in the Riesz estimate at every sampling scale. -/
noncomputable def sphereVolumeMaximalRadii (R C : ℝ) (i : ℕ) : ℝ :=
  if i % 2 = 0 then 6 * C * volumeDyadicRadius R (i / 2)
  else 4 * C * volumeDyadicRadius R (i / 2)

theorem sphereVolumeMaximalRadii_large (R C : ℝ) (j : ℕ) :
    sphereVolumeMaximalRadii R C (2 * j) = 3 * (2 * C * volumeDyadicRadius R j) := by
  rw [sphereVolumeMaximalRadii, if_pos (by omega), show (2 * j) / 2 = j by omega]
  ring

theorem sphereVolumeMaximalRadii_annulus (R C : ℝ) (i j : ℕ) :
    sphereVolumeMaximalRadii R C (2 * (i + j) + 1) =
      2 * volumeDyadicRadius (2 * C * volumeDyadicRadius R i) j := by
  rw [sphereVolumeMaximalRadii, if_neg (by omega), show (2 * (i + j) + 1) / 2 = i + j by omega]
  simp only [volumeDyadicRadius, pow_add]
  field_simp
  <;> ring

theorem sphereVolumeMaximalRadii_bounds {R C : ℝ} (hR : 0 < R) (hC : 0 < C) (i : ℕ) :
    0 < sphereVolumeMaximalRadii R C i ∧ sphereVolumeMaximalRadii R C i ≤ 6 * C * R := by
  have hpos : 0 < volumeDyadicRadius R (i / 2) := volumeDyadicRadius_pos hR _
  have hle : volumeDyadicRadius R (i / 2) ≤ R := volumeDyadicRadius_le_start hR.le _
  unfold sphereVolumeMaximalRadii
  split
  · exact ⟨by positivity, mul_le_mul_of_nonneg_left hle (by positivity)⟩
  · refine ⟨by positivity, (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 4 * C)).trans ?_⟩
    nlinarith [mul_pos hC hR]

end YauGap.Sampling
