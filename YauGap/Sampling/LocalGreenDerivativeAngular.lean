module

public import YauGap.Sampling.LocalGreenDerivative
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-! # Actual spherical angular displacement and tail-flux regularity -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Real
open scoped InnerProductSpace Topology ENNReal

namespace YauGap.Sampling

open YauGap.Geometry YauGap.Rotation InnerProductGeometry

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

theorem localGreenAngle_eq_angle {x y : F} (hx : ‖x‖=1) (hy : ‖y‖=1) :
    localGreenAngle x y=InnerProductGeometry.angle y x := by
  simp [localGreenAngle,InnerProductGeometry.angle,hx,hy]

theorem localGreenAngle_global_bound {x y : F} (hx : ‖x‖=1) (hy : ‖y‖=1) :
    localGreenAngle x y≤π/2*dist x y := by
  let a:=localGreenAngle x y
  let r:=dist x y
  have ha₀ : 0≤a := Real.arccos_nonneg _
  have haπ : a≤π := Real.arccos_le_pi _
  have hcos : Real.cos a=1-r^2/2 := by
    rw [show a=Real.arccos ⟪y,x⟫_ℝ from rfl,
      Real.cos_arccos (neg_one_le_real_inner_of_norm_eq_one hy hx)
        (real_inner_le_one_of_norm_eq_one hy hx)]
    exact localGreen_inner_chord hx hy
  have H := Real.cos_le_one_sub_mul_cos_sq (show |a|≤π by rwa [abs_of_nonneg ha₀])
  rw [hcos] at H
  have H' : 2 / π^2 * a^2≤r^2/2 := by linarith
  have hh := mul_le_mul_of_nonneg_left H' (sq_nonneg π)
  have he : π^2*(2/π^2*a^2)=2*a^2 := by field_simp [pi_ne_zero]
  rw [he] at hh
  apply le_of_sq_le_sq _ (mul_nonneg pi_div_two_pos.le dist_nonneg)
  nlinarith only [hh]

/-- Exact global angular distance difference in chord metric, including
the poles by the continuous angular distance (not Green pole values). -/
theorem localGreenAngle_difference {x z y : F} (hx : ‖x‖=1) (hz : ‖z‖=1)
    (hy : ‖y‖=1) :
    |localGreenAngle x y-localGreenAngle z y|≤π/2*dist x z := by
  rw [localGreenAngle_eq_angle hx hy,localGreenAngle_eq_angle hz hy]
  have h1 := InnerProductGeometry.angle_le_angle_add_angle y z x
  have h2 := InnerProductGeometry.angle_le_angle_add_angle y x z
  have hB := localGreenAngle_global_bound hx hz
  rw [localGreenAngle_eq_angle hx hz] at hB
  rw [angle_comm x z] at h2
  apply abs_le.mpr
  constructor <;> linarith

theorem localGreenTail_difference (n : ℕ) (a b : ℝ) :
    |localGreenTail F n a-localGreenTail F n b|≤sphericalRadialAreaRatio F n*|a-b| := by
  let ω:=sphericalRadialAreaRatio F n
  let d : ℝ→ℝ := fun l=>ω*Real.sin l^n
  have hω : 0<ω:=sphericalRadialAreaRatio_pos n
  have hd : Continuous d := continuous_const.mul (Real.continuous_sin.pow _)
  have he : localGreenTail F n a-localGreenTail F n b=∫ l in a..b,d l := by
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hd.intervalIntegrable (μ:=volume) a b) (hd.intervalIntegrable b π)
    change (∫ l in a..b,d l)+localGreenTail F n b=localGreenTail F n a at h
    exact sub_eq_iff_eq_add.mpr h.symm
  rw [he]
  have hB (l : ℝ) (_ : l∈uIoc a b) : ‖d l‖≤ω := by
    rw [norm_mul,Real.norm_of_nonneg hω.le,norm_pow,Real.norm_eq_abs]
    simpa only [one_pow,mul_one] using mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one l) n) hω.le
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hB
  rw [Real.norm_eq_abs,abs_sub_comm b a,mul_comm] at h
  simpa only [mul_comm] using h

/-- Uniform derivative of the actual radial primitive on any acute angular
annulus, expressed by the smallest sine on that annulus. -/
theorem localGreen_radial_difference (n : ℕ)
    (b : OrthonormalBasis (Fin (n+2)) ℝ F) (y : sphere (0:F) 1)
    {a c : ℝ} (ha : 0<a) (hc : c≤π/2) (hac : a≤c) :
    |sphericalGlobalGreenRadial F n a-sphericalGlobalGreenRadial F n c|≤
      (c-a)/(sphericalRadialAreaRatio F n*Real.sin a^n) := by
  let ω:=sphericalRadialAreaRatio F n
  let d : ℝ→ℝ := fun l=>ω*Real.sin l^n
  let Q : ℝ→ℝ := fun l=> ∫ u in π..l,d u
  have hω : 0<ω:=sphericalRadialAreaRatio_pos n
  have hPi : c<π := hc.trans_lt (by linarith [pi_pos])
  have hM (l : ℝ) (hl : l∈Icc a c) : l∈Ioo 0 π:=⟨ha.trans_le hl.1,hl.2.trans_lt hPi⟩
  have hDen : 0<d a:=mul_pos hω (pow_pos (Real.sin_pos_of_pos_of_lt_pi ha (hac.trans_lt hPi)) _)
  have hI : IntervalIntegrable (fun l=>Q l/d l) volume a c := by
    have hd : Continuous d:=continuous_const.mul (Real.continuous_sin.pow _)
    have hQ : ContinuousOn Q (Ioo 0 π) :=
      ((hd.intervalIntegrable 0 π).absolutelyContinuousOnInterval_intervalIntegral
        (c:=π) right_mem_uIcc).continuousOn.mono (by rw [uIcc_of_le pi_pos.le];exact Ioo_subset_Icc_self)
    have hC := hQ.div hd.continuousOn (fun l hl=> (mul_pos hω (pow_pos
      (Real.sin_pos_of_pos_of_lt_pi hl.1 hl.2) _)).ne')
    exact (hC.mono (by rw [uIcc_of_le hac]; exact hM)).intervalIntegrable
  have he : sphericalGlobalGreenRadial F n c-sphericalGlobalGreenRadial F n a=
      ∫ l in a..c,Q l/d l:=by
    have hae : a∈Ioo 0 π := ⟨ha,hac.trans_lt hPi⟩
    have hce : c∈Ioo 0 π := ⟨ha.trans_le hac,hPi⟩
    unfold sphericalGlobalGreenRadial greenFluxPrimitive
    rw [if_pos hce,if_pos hae]
    change (∫ l in π/2..c,Q l/d l)-(∫ l in π/2..a,Q l/d l)=_
    have hExt : IntervalIntegrable (fun l=>Q l/d l) volume (π/2) a := by
      have hd : Continuous d:=continuous_const.mul (Real.continuous_sin.pow _)
      have hQ : ContinuousOn Q (Ioo 0 π) :=
        ((hd.intervalIntegrable 0 π).absolutelyContinuousOnInterval_intervalIntegral
          (c:=π) right_mem_uIcc).continuousOn.mono (by rw [uIcc_of_le pi_pos.le];exact Ioo_subset_Icc_self)
      have hsub : uIcc (π/2) a⊆Ioo 0 π := fun l hl=>
        ⟨(lt_min pi_div_two_pos ha).trans_le hl.1,
          hl.2.trans_lt (max_lt (by linarith [pi_pos]) (hac.trans_lt hPi))⟩
      exact ((hQ.div hd.continuousOn
        (fun l hl=> (mul_pos hω (pow_pos (Real.sin_pos_of_pos_of_lt_pi hl.1 hl.2) _)).ne')).mono hsub).intervalIntegrable
    have h := intervalIntegral.integral_add_adjacent_intervals hExt hI
    linarith
  have hB (l : ℝ) (hl : l∈uIoc a c) : ‖Q l/d l‖≤1/d a := by
    have hLc' := uIoc_subset_uIcc hl
    have hLc : l∈Icc a c := by rwa [uIcc_of_le hac] at hLc'
    have hD : d a≤d l := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sin_pos_of_pos_of_lt_pi ha (hac.trans_lt hPi)).le
        (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (hLc.2.trans hc) hLc.1) n) hω.le
    have hQ := sphericalGlobalGreen_flux_bound n b y (hM l hLc)
    rw [norm_div,Real.norm_eq_abs,Real.norm_of_nonneg (hDen.le.trans hD)]
    exact (div_le_div_of_nonneg_right hQ (hDen.le.trans hD)).trans
      (div_le_div_of_nonneg_left zero_le_one hDen hD)
  rw [abs_sub_comm,he,←Real.norm_eq_abs]
  have H := intervalIntegral.norm_integral_le_of_norm_le_const hB
  rw [abs_of_nonneg (sub_nonneg.mpr hac)] at H
  exact H.trans_eq (by change (1/d a)*(c-a)=(c-a)/d a; ring)

end YauGap.Sampling
