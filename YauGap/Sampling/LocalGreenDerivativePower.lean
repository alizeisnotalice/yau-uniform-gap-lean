module

public import YauGap.Sampling.LocalRadialCancellationFirstOrder

/-! # Uniform single-center fractional remainder budget -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace YauGap.Sampling

variable {Z : Type*} [PseudoMetricSpace Z] [SecondCountableTopology Z]
  [MeasurableSpace Z] [BorelSpace Z]

/-- The actual inverse-power budget with all scale factors explicit
and only growth at the one chosen center. -/
theorem localInversePower_center_explicit (η : Measure Z) (n : ℕ)
    {a R K : ℝ} (ha : 0≤a) (han : a<(n:ℝ)) (hR : 0<R) (hK : 0≤K)
    (p : Z) (hGrowth : ∀ s:ℝ,0<s→s≤2*R→η (ball p s)≤ENNReal.ofReal (K*s^n)) :
    (∫⁻ y,localInversePower a R p y ∂η)≤
      ENNReal.ofReal (K*2^n*R^((n:ℝ)-a)/(1-(1/2:ℝ)^((n:ℝ)-a))) := by
  let α := (n:ℝ)-a
  let q := (1/2:ℝ)^α
  let G (j : ℕ) := (K*2^n)*volumeDyadicRadius R j^α
  have hα : 0<α := sub_pos.mpr han
  have hq : 0≤q ∧ q<1 := ⟨Real.rpow_nonneg (by norm_num) _,Real.rpow_lt_one (by norm_num) (by norm_num) hα⟩
  have he (j : ℕ) : G j=(K*2^n)*R^α*q^j := by
    dsimp [G,q,volumeDyadicRadius]
    rw [show R/(2:ℝ)^j=R*(1/2)^j by rw [div_eq_mul_inv,one_div,inv_pow],
      Real.mul_rpow hR.le (by positivity)]
    have hp : ((1/2:ℝ)^j)^α = ((1/2:ℝ)^α)^j := by
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : 0≤(1/2:ℝ)),mul_comm (j:ℝ) α,
        Real.rpow_mul (by norm_num : 0≤(1/2:ℝ)),Real.rpow_natCast]
    rw [hp]
    ring
  have hs : Summable G := ((summable_geometric_of_abs_lt_one
    (by rw [abs_of_nonneg hq.1]; exact hq.2)).mul_left ((K*2^n)*R^α)).congr fun j=>(he j).symm
  have hnn (j : ℕ) : 0≤G j := mul_nonneg (by positivity)
    (Real.rpow_nonneg (volumeDyadicRadius_pos hR j).le _)
  have hsum : ∑' j,G j=(K*2^n)*R^α/(1-q) := by
    simp_rw [he]
    rw [tsum_mul_left,tsum_geometric_of_abs_lt_one (by rw [abs_of_nonneg hq.1]; exact hq.2)]
    ring
  calc
    _ ≤ ∫⁻ y,∑' j,localInversePowerAnnulus a (volumeDyadicRadius R j) p y∂η :=
      lintegral_mono (localInversePower_le_tsum_annulus a hR p)
    _ = ∑' j,∫⁻ y,localInversePowerAnnulus a (volumeDyadicRadius R j) p y∂η := by
      apply lintegral_tsum
      intro j
      exact ((measurable_localInversePowerAnnulus a (volumeDyadicRadius R j)).comp
        (measurable_const.prodMk measurable_id)).aemeasurable
    _ ≤ ∑' j,ENNReal.ofReal (G j) := by
      apply ENNReal.tsum_le_tsum
      intro j
      have hj := volumeDyadicRadius_pos hR j
      exact localInversePower_annulus_integral ha hj η n K hK p
        (hGrowth _ (by positivity) (by linarith [volumeDyadicRadius_le_start hR.le j]))
    _ = _ := by rw [←ENNReal.ofReal_tsum_of_nonneg hnn hs,hsum]

/-- The first-order logarithmic modulus is bounded by a half-order
Hölder modulus, with a uniform numerical factor. -/
theorem localGreen_log_modulus_half {u : ℝ} (hu : 0<u) (hu1 : u≤1) :
    u*(1+Real.log u⁻¹)≤2*u^(1/2:ℝ) := by
  let v:=Real.sqrt u
  have hv : 0<v:=Real.sqrt_pos.mpr hu
  have hv2 : v^2=u:=Real.sq_sqrt hu.le
  have hlog : Real.log u⁻¹=2*Real.log v⁻¹ := by
    rw [←hv2,←inv_pow,Real.log_pow]
    norm_num
  have H := Real.log_le_sub_one_of_pos (inv_pos.mpr hv)
  have hV := mul_le_mul_of_nonneg_left H (show 0≤2*u by positivity)
  rw [hlog,←Real.sqrt_eq_rpow,←hv2]
  have he : (2*v^2)*v⁻¹=2*v := by field_simp [hv.ne']
  have hT : 2*v^2*(v⁻¹-1)=2*v-2*v^2 := by rw [mul_sub,he,mul_one]
  rw [←hv2,hT] at hV
  rw [Real.sqrt_sq hv.le]
  nlinarith [sq_nonneg v]

theorem localGreen_log_modulus_scaled {r R : ℝ} (hr : 0<r) (hR : 0<R) (hrR : r≤R) :
    (r/R)*(1+Real.log (R/r))≤2*r^(1/2:ℝ)/R^(1/2:ℝ) := by
  have h := localGreen_log_modulus_half (div_pos hr hR) ((div_le_one hR).mpr hrR)
  rw [inv_div,Real.div_rpow hr.le hR.le] at h
  convert h using 1 <;> ring

end YauGap.Sampling
