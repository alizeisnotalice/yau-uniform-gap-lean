module

public import YauGap.Rotation.ExponentialGreenMean

@[expose] public section

open MeasureTheory Set Real Filter
open scoped ENNReal InnerProductSpace Topology

namespace YauGap.Rotation

noncomputable section

/-- The radial primitive of a given flux, anchored at the equator. Integrals
in the open distance interval stay away from both poles. -/
def greenFluxPrimitive (n : ℕ) (ω : ℝ) (F : ℝ → ℝ) (l : ℝ) : ℝ :=
  if l ∈ Ioo 0 π then ∫ a in π / 2..l, F a / (ω * Real.sin a ^ n) else 0

/-- The equatorial primitive has the stated flux at every non-polar radius. -/
theorem greenFluxPrimitive_hasDerivAt (n : ℕ) {ω l : ℝ} {F : ℝ → ℝ}
    (hω : 0 < ω) (hF : ContinuousOn F (Ioo 0 π)) (hl : l ∈ Ioo 0 π) :
    HasDerivAt (greenFluxPrimitive n ω F) (F l / (ω * Real.sin l ^ n)) l := by
  let G := fun a ↦ F a / (ω * Real.sin a ^ n)
  have hG : ContinuousOn G (Ioo 0 π) := hF.div
    (continuous_const.mul (Real.continuous_sin.pow _)).continuousOn (fun a ha ↦
      (mul_pos hω (pow_pos (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2) _)).ne')
  have hEquator : π / 2 ∈ Ioo (0 : ℝ) π := by
    exact ⟨pi_div_two_pos, by linarith [pi_pos]⟩
  have hSub : uIcc (π / 2) l ⊆ Ioo (0 : ℝ) π := fun _ ha ↦
    ⟨(lt_min hEquator.1 hl.1).trans_le ha.1, ha.2.trans_lt (max_lt hEquator.2 hl.2)⟩
  have hInt : IntervalIntegrable G volume (π / 2) l := (hG.mono hSub).intervalIntegrable
  have hm := hG.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo l hl
  have hd := intervalIntegral.integral_hasDerivAt_right hInt hm
    ((hG l hl).continuousAt (Ioo_mem_nhds hl.1 hl.2))
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hl.1 hl.2] with a ha
  simp only [greenFluxPrimitive, ite_eq_left ha, G]

/-- A primitive of the negative tail mass solves the radial Green equation.
For the uniform spherical source this gives the global kernel, with its
additive constant fixed first by the equator. -/
theorem greenFluxPrimitive_tail_weak (n : ℕ) {ω : ℝ} {k φ : ℝ → ℝ}
    (hω : 0 < ω) (hk : IntegrableOn (fun a ↦ k a * (ω * Real.sin a ^ n)) (Icc 0 π))
    (hφ : AbsolutelyContinuousOnInterval φ 0 π) :
    let d := fun a : ℝ ↦ ω * Real.sin a ^ n
    let G := greenFluxPrimitive n ω (fun l ↦ ∫ a in π..l, k a * d a)
    (∫ a in Ioo 0 π, deriv G a * d a * deriv φ a) =
      φ 0 * (∫ a in 0..π, k a * d a) - ∫ a in 0..π, k a * d a * φ a := by
  let d := fun a : ℝ ↦ ω * Real.sin a ^ n
  let w := fun a ↦ k a * d a
  let F := fun l ↦ ∫ a in π..l, w a
  let G := greenFluxPrimitive n ω F
  have hInt : IntervalIntegrable w volume 0 π := by
    apply IntegrableOn.intervalIntegrable
    simpa only [uIcc_of_le pi_pos.le, w, d] using hk
  have hFAC : AbsolutelyContinuousOnInterval F 0 π :=
    hInt.absolutelyContinuousOnInterval_intervalIntegral (c := π) right_mem_uIcc
  have hF : ContinuousOn F (Ioo 0 π) := hFAC.continuousOn.mono (by
    rw [uIcc_of_le pi_pos.le]
    exact Ioo_subset_Icc_self)
  have hD : (∫ a in 0..π, deriv F a * φ a) = ∫ a in 0..π, w a * φ a := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hInt.ae_hasDerivAt_integral] with a ha hu
    rw [(ha (uIoc_subset_uIcc hu) π right_mem_uIcc).deriv]
  have hParts := hFAC.integral_mul_deriv_eq_deriv_mul hφ
  have hF₀ : F 0 = -(∫ a in 0..π, w a) := intervalIntegral.integral_symm 0 π
  have hFπ : F π = 0 := intervalIntegral.integral_same
  rw [hF₀, hFπ, zero_mul, hD] at hParts
  change (∫ a in Ioo 0 π, deriv G a * d a * deriv φ a) =
    φ 0 * (∫ a in 0..π, w a) - ∫ a in 0..π, w a * φ a
  calc
    _ = ∫ a in Ioo 0 π, F a * deriv φ a := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro a ha
      change deriv (greenFluxPrimitive n ω F) a * (ω * Real.sin a ^ n) * deriv φ a = _
      rw [(greenFluxPrimitive_hasDerivAt n hω hF ha).deriv, div_mul_cancel₀ _]
      exact (mul_pos hω (pow_pos (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2) _)).ne'
    _ = _ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le pi_pos.le, hParts]
      ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]

/-- The radial Jacobian on the whole sphere has unit mass in the probability
normalization. -/
theorem sphericalRadialAreaRatio_integral (n : ℕ) (b : OrthonormalBasis (Fin (n + 2)) ℝ F)
    (y : Metric.sphere (0 : F) 1) :
    (∫ a in 0..π, sphericalRadialAreaRatio F n * Real.sin a ^ n) = 1 := by
  let ω := sphericalRadialAreaRatio F n
  let d := fun a : ℝ ↦ ω * Real.sin a ^ n
  have hω := sphericalRadialAreaRatio_pos (F := F) n
  have hCont : Continuous d := continuous_const.mul (Real.continuous_sin.pow _)
  have hInt : IntegrableOn d (Ioo 0 π) :=
    hCont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hPos : 0 ≤ᵐ[volume.restrict (Ioo 0 π)] d := ae_restrict_of_forall_mem measurableSet_Ioo
    (fun a ha ↦ mul_nonneg hω.le (pow_nonneg (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2).le _))
  have h := lintegral_sphericalProbability_angle n b y (f := fun _ ↦ 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one] at h
  have hMass : (∫⁻ a in Ioo 0 π, ENNReal.ofReal (d a)) = 1 := by
    rw [h, ← lintegral_const_mul _ (f := fun a : ℝ ↦ ENNReal.ofReal (Real.sin a ^ n))
      (Real.continuous_sin.pow n).measurable.ennreal_ofReal]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro a _
    change ENNReal.ofReal (ω * Real.sin a ^ n) = ENNReal.ofReal ω * ENNReal.ofReal (Real.sin a ^ n)
    rw [ENNReal.ofReal_mul hω.le]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hPos] at hMass
  have hMass' := congrArg ENNReal.toReal hMass
  rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hPos), ENNReal.toReal_one,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le pi_pos.le] at hMass'

/-- The equatorial representative of the global Green kernel for the spherical
probability measure. Its radial source has the pole mass and uniform background. -/
def sphericalGlobalGreenRadial (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (n : ℕ) : ℝ → ℝ :=
  let ω := sphericalRadialAreaRatio F n
  greenFluxPrimitive n ω (fun l ↦ ∫ a in π..l, ω * Real.sin a ^ n)

theorem sphericalGlobalGreenRadial_weak (n : ℕ) (b : OrthonormalBasis (Fin (n + 2)) ℝ F)
    (y : Metric.sphere (0 : F) 1) {φ : ℝ → ℝ} (hφ : AbsolutelyContinuousOnInterval φ 0 π) :
    let d := fun a : ℝ ↦ sphericalRadialAreaRatio F n * Real.sin a ^ n
    (∫ a in Ioo 0 π, deriv (sphericalGlobalGreenRadial F n) a * d a * deriv φ a) =
      φ 0 - ∫ a in 0..π, d a * φ a := by
  let ω := sphericalRadialAreaRatio F n
  have hInt : IntegrableOn (fun a ↦ ω * Real.sin a ^ n) (Icc 0 π) :=
    (continuous_const.mul (Real.continuous_sin.pow _)).integrableOn_Icc
  have h := greenFluxPrimitive_tail_weak n (sphericalRadialAreaRatio_pos (F := F) n)
    (k := fun _ ↦ 1) (by simpa only [one_mul] using hInt) hφ
  simpa only [sphericalGlobalGreenRadial, one_mul, sphericalRadialAreaRatio_integral n b y, mul_one] using h

end

end YauGap.Rotation
