module

public import YauGap.Rotation.ExponentialMeridianIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public noncomputable section
open Set MeasureTheory Metric Real Filter
open scoped Topology InnerProductSpace ENNReal
namespace YauGap.Rotation

/-- Exact shell coordinate receiver. Its profile is a signed continuous bump,
not a positivity hypothesis. The factor sin^(n-1) is the true Jacobian after
substitution by the chord-height coordinate cos(a). -/
theorem capBoundaryShell_radial (n : ℕ) (hn : 1 ≤ n) {τ t : ℝ}
    (hτ : -1 < τ) (ht : 0 < t) (hτt : τ+t < 1)
    {W f : ℝ → ℝ} (hW : Continuous W) (hf : Continuous f)
    (hWs : ∀ x ∉ Icc (0:ℝ) 1, W x=0) :
    (∫ a in 0..π, Real.sin a^n * (W ((Real.cos a-τ)/t)/t) * f a) =
      ∫ u in 0..1, W u * Real.sin (Real.arccos (τ+t*u))^(n-1) *
        f (Real.arccos (τ+t*u)) := by
  let G (z : ℝ) := W ((z-τ)/t)/t * Real.sin (Real.arccos z)^(n-1) * f (Real.arccos z)
  have hG : Continuous G := (( (hW.comp ((continuous_id.sub continuous_const).div_const t)).div_const t).mul
      ((Real.continuous_sin.comp Real.continuous_arccos).pow _)).mul (hf.comp Real.continuous_arccos)
  have H := intervalIntegral.integral_comp_mul_deriv
    (a:=0) (b:=π) (f:=Real.cos) (f':=fun a=>-Real.sin a)
    (fun a _=>Real.hasDerivAt_cos a) Real.continuous_sin.neg.continuousOn hG
  simp only [Real.cos_zero, Real.cos_pi, Function.comp_apply] at H
  have H' : (∫ a in 0..π, G (Real.cos a)*Real.sin a) = ∫ z in -1..1,G z := by
    simp only [mul_neg, intervalIntegral.integral_neg] at H
    rw [intervalIntegral.integral_symm (-1:ℝ) 1] at H
    exact neg_injective H
  have h1 : (∫ a in 0..π, Real.sin a^n * (W ((Real.cos a-τ)/t)/t) * f a) =
      ∫ a in 0..π,G (Real.cos a)*Real.sin a := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le pi_pos.le]
    intro a ha
    dsimp [G]
    rw [Real.arccos_cos ha.1 ha.2]
    conv_lhs => rw [show n=n-1+1 by omega, pow_succ]
    ring
  have hleft : (∫ z in (-1:ℝ)..τ,G z)=0 := by
    rw [← intervalIntegral.integral_zero (a:=(-1:ℝ)) (b:=τ)]
    apply intervalIntegral.integral_congr_Ioo_of_le hτ.le
    intro z hz
    have hz' : (z-τ)/t ∉ Icc (0:ℝ) 1 := by
      intro hz'
      exact (not_le_of_gt (div_neg_of_neg_of_pos (sub_neg.mpr hz.2) ht)) hz'.1
    simp [G,hWs _ hz']
  have hright : (∫ z in τ+t..1,G z)=0 := by
    rw [← intervalIntegral.integral_zero (a:=τ+t) (b:=(1:ℝ))]
    apply intervalIntegral.integral_congr_Ioo_of_le hτt.le
    intro z hz
    have hz' : (z-τ)/t ∉ Icc (0:ℝ) 1 := by
      intro hz'
      have hh := (div_le_iff₀ ht).mp hz'.2
      linarith [hz.1]
    simp [G,hWs _ hz']
  have h2 : (∫ z in (-1:ℝ)..1,G z) = ∫ z in τ..τ+t,G z := by
    have H1 := intervalIntegral.integral_add_adjacent_intervals
      (hG.intervalIntegrable (μ:=volume) (-1) τ) (hG.intervalIntegrable (μ:=volume) τ (τ+t))
    have H2 := intervalIntegral.integral_add_adjacent_intervals
      (hG.intervalIntegrable (μ:=volume) (-1) (τ+t)) (hG.intervalIntegrable (μ:=volume) (τ+t) 1)
    rw [hleft,zero_add] at H1
    rw [hright,add_zero] at H2
    exact H2.symm.trans H1.symm
  have H3 := intervalIntegral.smul_integral_comp_mul_add (a:=0) (b:=1) G t τ
  simp only [mul_zero,zero_add,mul_one,smul_eq_mul,add_comm t τ] at H3
  rw [h1,H',h2,←H3,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  dsimp [G]
  have hu' : (t*u+τ-τ)/t=u := by field_simp [ht.ne']; ring
  rw [hu',add_comm (t*u) τ]
  ring_nf
  field_simp [ht.ne']

end YauGap.Rotation
