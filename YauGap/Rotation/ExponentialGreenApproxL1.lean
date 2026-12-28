module
public import YauGap.Rotation.ExponentialGreenTruncateSphere
public import YauGap.Rotation.ExponentialGreenAngleMeasure
public import YauGap.Rotation.ExponentialGreenAverageProduct
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public noncomputable section
open Set Filter Metric Real MeasureTheory MeasureTheory.Measure
open YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

def globalRadialFlux (n:ℕ) (a:ℝ):ℝ:=
  ∫ l in π..a,sphericalRadialAreaRatio (LocalAmbient n) n*Real.sin l^n

def globalTruncatedRadial (n:ℕ) (j:ℕ):ℝ→ℝ:=
  greenTruncatedPotential n (sphericalRadialAreaRatio (LocalAmbient n) n) (globalRadialFlux n) j

theorem globalRadialFlux_continuousOn :
    ContinuousOn (globalRadialFlux n) (Ioo 0 π) := by
  have hC : Continuous (fun a:ℝ=>sphericalRadialAreaRatio V n*Real.sin a^n):=
    continuous_const.mul (Real.continuous_sin.pow n)
  have H := ((hC.intervalIntegrable (μ:=volume) 0 π)
    |>.absolutelyContinuousOnInterval_intervalIntegral (c:=π) right_mem_uIcc).continuousOn
  have H':ContinuousOn (globalRadialFlux n) (uIcc 0 π):=H
  exact H'.mono (by rw [uIcc_of_le pi_pos.le];exact Ioo_subset_Icc_self)

theorem globalTruncatedRadial_spherical_C1 (j:ℕ) (y:V):
    ContDiff ℝ 1 (fun x:V=>globalTruncatedRadial n j (Real.arccos ⟪y,x⟫_ℝ)):=
  greenTruncatedPotential_spherical_C1 n (sphericalRadialAreaRatio_pos n) globalRadialFlux_continuousOn j y

/-- Real L¹ approximation of the genuine singular kernel, on the common
radius measure. Thus its receiver error is independent of the pole. -/
theorem globalTruncatedRadial_L1_tendsto :
    Tendsto (fun j=>∫ a,|globalTruncatedRadial n j a-sphericalGlobalGreenRadial V n a|
      ∂meridianRadiusProbability V n) atTop (𝓝 0):=by
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let y:S:=⟨b 0,mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 0)⟩
  let weight:=sphericalRadialAreaRatio V n
  have hω:0<weight:=sphericalRadialAreaRatio_pos n
  let d (a:ℝ):ℝ:=weight*Real.sin a^n
  let M:Measure ℝ:=volume.restrict (Ioo 0 π)
  haveI:IsFiniteMeasure M:=⟨by rw [show M=volume.restrict (Ioo 0 π) from rfl,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero];exact ENNReal.ofReal_lt_top⟩
  let f (j:ℕ) (a:ℝ):ℝ:=d a*|globalTruncatedRadial n j a-sphericalGlobalGreenRadial V n a|
  have hKj (j:ℕ):Continuous (globalTruncatedRadial n j):=
    (greenTruncatedPotential_C1 n hω globalRadialFlux_continuousOn j).continuous
  have hA (j:ℕ):Measurable (fun a:ℝ=>|globalTruncatedRadial n j a-sphericalGlobalGreenRadial V n a|):=
    continuous_abs.measurable.comp ((hKj j).measurable.sub (sphericalGlobalGreen_measurable n))
  have hD:Continuous d:=continuous_const.mul (Real.continuous_sin.pow n)
  have hF (j:ℕ):Measurable (f j):=hD.measurable.mul (hA j)
  have hEq (j:ℕ):(∫ a,|globalTruncatedRadial n j a-sphericalGlobalGreenRadial V n a|
      ∂meridianRadiusProbability V n)=∫ a,f j a∂M:=by
    have hd:Measurable (fun a:ℝ=>ENNReal.ofReal weight*ENNReal.ofReal (Real.sin a^n)):=
      measurable_const.mul (Real.continuous_sin.pow n).measurable.ennreal_ofReal
    rw [meridianRadiusProbability]
    change (∫ a,|globalTruncatedRadial n j a-sphericalGlobalGreenRadial V n a|
      ∂M.withDensity (fun a=>ENNReal.ofReal weight*ENNReal.ofReal (Real.sin a^n)))=_
    rw [integral_withDensity_eq_integral_toReal_smul hd
      (ae_of_all _ fun _=>ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioo] with a ha
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hω.le,
      ENNReal.toReal_ofReal (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨ha.1.le,ha.2.le⟩) _)]
    rfl
  have hlim:Tendsto (fun j=>∫ a,f j a∂M) atTop (𝓝 (∫ _ :ℝ,0∂M)):=by
    apply tendsto_integral_of_dominated_convergence (fun _=>π)
    · exact fun j=>(hF j).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioo] with a ha
      have hD:0≤d a:=mul_nonneg hω.le (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨ha.1.le,ha.2.le⟩) _)
      change ‖d a*|globalTruncatedRadial n j a-sphericalGlobalGreenRadial V n a|‖≤π
      rw [Real.norm_of_nonneg (mul_nonneg hD (abs_nonneg _))]
      have hTri:|globalTruncatedRadial n j a-sphericalGlobalGreenRadial V n a|≤
          |globalTruncatedRadial n j a|+|sphericalGlobalGreenRadial V n a|:=by
        simpa only [Real.norm_eq_abs] using norm_sub_le (globalTruncatedRadial n j a) (sphericalGlobalGreenRadial V n a)
      apply (mul_le_mul_of_nonneg_left hTri hD).trans
      have H1:=greenTruncatedPotential_weighted_bound n hω (B:=1) zero_le_one ha
        (fun a ha=>sphericalGlobalGreen_flux_bound n b y ha) j
      have H2:=sphericalGlobalGreen_weighted_bound n b y ha
      change |globalTruncatedRadial n j a| *d a≤1*(π/2) at H1
      change |sphericalGlobalGreenRadial V n a| *d a≤π/2 at H2
      rw [mul_add,mul_comm (d a),mul_comm (d a)]
      linarith
    · filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioo] with a ha
      apply tendsto_const_nhds.congr'
      filter_upwards [greenTruncatedPotential_eventually_eq n (weight:=weight) (F:=globalRadialFlux n) ha] with j hj
      have hh:globalTruncatedRadial n j a=sphericalGlobalGreenRadial V n a:=hj
      simp [f,hh]
  simp only [integral_zero] at hlim
  exact hlim.congr (fun j=>(hEq j).symm)

end YauGap.Rotation
