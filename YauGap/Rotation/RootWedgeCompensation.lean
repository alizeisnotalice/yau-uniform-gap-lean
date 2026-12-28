module
public import YauGap.Rotation.RootWedgeNormalScale

@[expose] public noncomputable section
open scoped ENNReal BigOperators
namespace YauGap.Rotation

/-- Improved area and inverse charge factor cancel locally, before adding
any patches. The zero-density patch has no source and is treated directly. -/
theorem root_wedge_compensate_local {δ Δ:ℝ} (hδ:0≤δ) (hΔ:δ≤Δ)
    (W E R J:ℝ≥0∞)
    (hW:W≤ENNReal.ofReal δ*E)
    (hEnergy:0<δ→E≤R+(ENNReal.ofReal δ)⁻¹*J) :
    W≤ENNReal.ofReal Δ*R+J := by
  rcases hδ.eq_or_lt with h|hp
  · rw [←h,ENNReal.ofReal_zero,zero_mul] at hW
    exact hW.trans (zero_le)
  · calc
      _ ≤ ENNReal.ofReal δ*(R+(ENNReal.ofReal δ)⁻¹*J) := hW.trans (mul_le_mul_right (hEnergy hp) _)
      _ = ENNReal.ofReal δ*R+J := by
        rw [mul_add,←mul_assoc,ENNReal.mul_inv_cancel (by simpa using hp) ENNReal.ofReal_ne_top,one_mul]
      _ ≤ _ := add_le_add_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hΔ) _) _

/-- The compensated factor can vary from patch to patch and scale to scale.
No positive global lower bound on any local density is used. -/
theorem root_wedge_compensate_sum {ι:Type*}(s:Finset ι)
    (δ:ι→ℝ) (Δ:ℝ) (W E R J a:ι→ℝ≥0∞)
    (hδ:∀i∈s,0≤δ i∧δ i≤Δ)
    (hW:∀i∈s,W i≤ENNReal.ofReal (δ i)*E i)
    (hE:∀i∈s,0<δ i→E i≤R i+(ENNReal.ofReal (δ i))⁻¹*J i) :
    ∑ i∈s,a i*W i ≤ ENNReal.ofReal Δ*(∑ i∈s,a i*R i)+(∑ i∈s,a i*J i) := by
  calc
    _ ≤ ∑ i∈s,a i*(ENNReal.ofReal Δ*R i+J i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_right (root_wedge_compensate_local (hδ i hi).1 (hδ i hi).2 _ _ _ _ (hW i hi) (hE i hi)) _
    _ = _ := by simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum];
                 congr 1; apply Finset.sum_congr rfl; intro i hi; ring

end YauGap.Rotation
