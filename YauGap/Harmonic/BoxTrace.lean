module

public import YauGap.Geometry.ReillyBoxIntegration

@[expose] public noncomputable section

open scoped ContDiff MeasureTheory
open Filter Function MeasureTheory Set

namespace YauGap.Harmonic

variable {d : ℕ} {a b : Fin (d + 1) → ℝ} {i : Fin (d + 1)}
variable {g : (Fin (d + 1) → ℝ) → ℝ}

/-- A weighted normal derivative identity for the trace on the lower face of a box. -/
theorem integral_box_sq_eq_lower_face_add (hab : a ≤ b)
    (hg : ∀ z ∈ Icc a b, ContDiffAt ℝ 1 g z) :
    (∫ z in Icc a b, g z ^ 2) =
      (b i - a i) * (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), (g (i.insertNth (a i) y)) ^ 2) +
        ∫ z in Icc a b, 2 * (b i - z i) * g z * fderiv ℝ g z (Pi.single i 1) := by
  let W : (Fin (d + 1) → ℝ) → ℝ := fun z => b i - z i
  let P : (Fin (d + 1) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let G (z : Fin (d + 1) → ℝ) := W z * g z ^ 2
  have hW : ContDiff ℝ 1 W := contDiff_const.sub P.contDiff
  have hG : ∀ z ∈ Icc a b, ContDiffAt ℝ 1 G z := fun z hz => hW.contDiffAt.mul ((hg z hz).pow 2)
  have hWd (z : Fin (d + 1) → ℝ) : HasFDerivAt W (-P) z := by
    have hh := (hasFDerivAt_const (b i) z).sub P.hasFDerivAt
    change HasFDerivAt W (0 - P) z at hh
    rwa [zero_sub] at hh
  have hpart (z : Fin (d + 1) → ℝ) (hz : z ∈ Icc a b) :
      fderiv ℝ G z (Pi.single i 1) = - (g z ^ 2) + 2 * W z * g z * fderiv ℝ g z (Pi.single i 1) := by
    have hdg := (hg z hz).differentiableAt_one.hasFDerivAt
    have hd := ((hWd z).mul (hdg.mul hdg)).fderiv
    have hGeq : G = W * (g * g) := by funext w; simp [G, pow_two]
    rw [hGeq, hd]
    simp [P, smul_eq_mul]
    ring
  have hBot (y : Fin d → ℝ) : G (i.insertNth (a i) y) = (b i - a i) * g (i.insertNth (a i) y) ^ 2 := by
    simp [G, W]
  have hTop (y : Fin d → ℝ) : G (i.insertNth (b i) y) = 0 := by
    simp [G, W]
  have hbox := Geometry.integral_box_partial_eq_faces hab i hG
  rw [setIntegral_congr_fun measurableSet_Icc hpart] at hbox
  simp only [hBot, hTop, integral_zero, integral_const_mul, zero_sub] at hbox
  have hI : IntegrableOn (fun z => g z ^ 2) (Icc a b) :=
    (show ContinuousOn (fun z => g z ^ 2) (Icc a b) from
      fun z hz => ((hg z hz).pow 2).continuousAt.continuousWithinAt).integrableOn_Icc
  have hcross : IntegrableOn (fun z => 2 * W z * g z * fderiv ℝ g z (Pi.single i 1)) (Icc a b) := by
    apply ContinuousOn.integrableOn_Icc
    intro z hz
    have hD := ((hg z hz).continuousAt_fderiv (by simp)).clm_apply
      (continuousAt_const (y := Pi.single i (1 : ℝ)))
    exact (((continuousAt_const.mul hW.continuous.continuousAt).mul (hg z hz).continuousAt).mul
      hD).continuousWithinAt
  have hIneg : IntegrableOn (fun z => - (g z ^ 2)) (Icc a b) := hI.neg
  rw [integral_add hIneg hcross, integral_neg] at hbox
  linarith

/-- The face trace in `L²` is bounded by the value and normal derivative in the box.
The estimate applies to either side after reversing the distinguished coordinate. -/
theorem integral_lower_face_sq_le_box_interpolation (hab : a ≤ b) (hr : 0 < b i - a i)
    {η : ℝ} (hη : 0 < η)
    (hg : ∀ z ∈ Icc a b, ContDiffAt ℝ 1 g z) :
    (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), (g (i.insertNth (a i) y)) ^ 2) ≤
      ((b i - a i)⁻¹ + η⁻¹) * (∫ z in Icc a b, (g z) ^ 2) +
        η * ∫ z in Icc a b, (fderiv ℝ g z (Pi.single i 1)) ^ 2 := by
  let r := b i - a i
  let mass := ∫ z in Icc a b, (g z) ^ 2
  let energy := ∫ z in Icc a b, (fderiv ℝ g z (Pi.single i 1)) ^ 2
  let face := ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), (g (i.insertNth (a i) y)) ^ 2
  let mixed := ∫ z in Icc a b, 2 * (b i - z i) * g z * fderiv ℝ g z (Pi.single i 1)
  have hmass : mass = r * face + mixed := integral_box_sq_eq_lower_face_add (i := i) hab hg
  have hG : ContinuousOn g (Icc a b) := fun z hz => (hg z hz).continuousAt.continuousWithinAt
  have hD : ContinuousOn (fun z => fderiv ℝ g z (Pi.single i 1)) (Icc a b) := fun z hz =>
    (((hg z hz).continuousAt_fderiv (by simp)).clm_apply continuousAt_const).continuousWithinAt
  have hW : ContinuousOn (fun z => b i - z i) (Icc a b) :=
    continuousOn_const.sub (continuous_apply i).continuousOn
  have hcross : IntegrableOn
      (fun z => 2 * (b i - z i) * g z * fderiv ℝ g z (Pi.single i 1)) (Icc a b) :=
    (((continuousOn_const.mul hW).mul hG).mul hD).integrableOn_Icc
  have hI₁ : IntegrableOn (fun z => g z ^ 2) (Icc a b) volume := (hG.pow 2).integrableOn_Icc
  have hI₂ : IntegrableOn (fun z => (fderiv ℝ g z (Pi.single i 1)) ^ 2) (Icc a b) volume :=
    (hD.pow 2).integrableOn_Icc
  have hbd : -mixed ≤ r * (η⁻¹ * mass + η * energy) := by
    rw [← integral_neg, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hI₁.const_mul _) (hI₂.const_mul _), ← integral_const_mul]
    apply setIntegral_mono_on hcross.neg (((hI₁.const_mul _).add (hI₂.const_mul _)).const_mul r)
      measurableSet_Icc
    intro z hz
    let w := b i - z i
    let u := fderiv ℝ g z (Pi.single i 1)
    have hw : 0 ≤ w := sub_nonneg.mpr (hz.2 i)
    have hwr : w ≤ r := sub_le_sub_left (hz.1 i) _
    have hYoung : 0 ≤ η⁻¹ * g z ^ 2 + η * u ^ 2 + 2 * g z * u := by
      convert div_nonneg (sq_nonneg (g z + η * u)) hη.le using 1
      field_simp
      ring
    change -(2 * w * g z * u) ≤ r * (η⁻¹ * g z ^ 2 + η * u ^ 2)
    calc
      _ ≤ w * (η⁻¹ * g z ^ 2 + η * u ^ 2) := by nlinarith [mul_nonneg hw hYoung]
      _ ≤ _ := mul_le_mul_of_nonneg_right hwr (by positivity)
  change face ≤ (r⁻¹ + η⁻¹) * mass + η * energy
  apply (mul_le_mul_iff_right₀ hr).mp
  calc
    r * face ≤ mass + r * (η⁻¹ * mass + η * energy) := by linarith
    _ = (r * r⁻¹ + r * η⁻¹) * mass + r * η * energy := by rw [mul_inv_cancel₀ hr.ne']; ring
    _ = r * ((r⁻¹ + η⁻¹) * mass + η * energy) := by ring

end YauGap.Harmonic
