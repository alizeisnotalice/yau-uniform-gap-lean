module
public import YauGap.Rotation.ExponentialGreenConvolutionIdentity
public import YauGap.Rotation.ExponentialGreenAverageContinuity
public import YauGap.Rotation.ExponentialGreenHaarAverage
public import YauGap.Rotation.ExponentialBallInversion
public import YauGap.Rotation.ExponentialGreenMean

@[expose] public noncomputable section
open Set Filter Metric Real MeasureTheory MeasureTheory.Measure
open YauGap.Geometry YauGap.Hodge
open scoped Topology InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

theorem sphereCompactGreen_convolution_pointwise (y:S) {v:V} (hv:‖v‖=1) (hyv:⟪(y:V),v⟫_ℝ=0)
    {ν:Measure (orthogonalStabilizer (y:V))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    {k:ℝ→ℝ} (hkm:Measurable k) {t C:ℝ} (ht:0<t) (htπ:t≤π/2) (hC:0≤C)
    (hKb:∀ a∈Icc 0 π,0≤k a ∧ k a≤C)
    (hSupp:∀ a∈Icc t π,k a=0)
    (hk:IntegrableOn (fun a=>k a*(sphericalRadialAreaRatio V n*Real.sin a^n)) (Icc 0 π))
    (hMass:(∫ a in 0..π,k a*(sphericalRadialAreaRatio V n*Real.sin a^n))=1)
    (haMass:∫ x:S,k (sphericalRotationDistance y x) ∂ρ=1)
    (hKI:Integrable (fun x:S=>radialCompactGreen n (sphericalRadialAreaRatio V n) t k
      (sphericalRotationDistance y x)) ρ)
    {x:S} (hx:sphericalRotationDistance y x∈Ioo 0 π):
    sphereGlobalGreenKernel y x-
      sphereGlobalGreenAverage (fun z=>k (sphericalRotationDistance y z)) x=
      radialCompactGreen n (sphericalRadialAreaRatio V n) t k (sphericalRotationDistance y x)-
        ∫ z:S,radialCompactGreen n (sphericalRadialAreaRatio V n) t k
          (sphericalRotationDistance y z)∂ρ := by
  letI:=sphereProbability_openPos n
  let a (z:S):ℝ:=k (sphericalRotationDistance y z)
  let K (z:S):ℝ:=radialCompactGreen n (sphericalRadialAreaRatio V n) t k (sphericalRotationDistance y z)
  let r (z:S):ℝ:=sphericalRotationDistance y z
  have hr:Continuous r:=Real.continuous_arccos.comp (continuous_const.inner continuous_subtypeVal)
  let O:=r ⁻¹' Ioo 0 π
  have hO:IsOpen O:=isOpen_Ioo.preimage hr
  have ha:Measurable a:=hkm.comp hr.measurable
  have hab(z:S):‖a z‖≤C:=by
    have H:=hKb (r z) ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
    exact (Real.norm_of_nonneg H.1).trans_le H.2
  have hAvg:=sphereGlobalGreenAverage_continuous ha hC hab
  have hG : ContinuousOn (sphereGlobalGreenKernel y) O:=by
    have hF:ContinuousOn (fun l=>∫ a in π..l,sphericalRadialAreaRatio V n*Real.sin a^n) (Ioo 0 π):=
      globalRadialFlux_continuousOn
    have hh:ContinuousOn (sphericalGlobalGreenRadial V n) (Ioo 0 π):=fun l hl=>
      (greenFluxPrimitive_hasDerivAt n (sphericalRadialAreaRatio_pos n) hF hl).continuousAt.continuousWithinAt
    exact hh.comp hr.continuousOn (fun _ hz=>hz)
  have hK:ContinuousOn K O:=by
    have hh:ContinuousOn (radialSourcePotential n k) (Ioo 0 π):=fun l hl=>
      (greenFluxPrimitive_hasDerivAt n (sphericalRadialAreaRatio_pos n)
        (radialSourceFlux_continuous hk).continuousOn hl).continuousAt.continuousWithinAt
    rw [radialSourcePotential_eq_compact ht htπ hk hSupp] at hh
    exact hh.comp hr.continuousOn (fun _ hz=>hz)
  have H:=sphereCompactGreen_convolution_ae y hv hyv (ν:=ν) hkm ht htπ hC hKb hSupp hk hMass haMass hKI
  exact eqOn_open_of_ae_eq (ae_restrict_of_ae H) hO (hG.sub hAvg.continuousOn)
    (hK.sub continuousOn_const) hx

theorem radialSource_mass_of_spherical (y:S) {k:ℝ→ℝ} (hkm:Measurable k)
    (hm:∫ x:S,k (sphericalRotationDistance y x)∂ρ=1):
    (∫ a in 0..π,k a*(sphericalRadialAreaRatio V n*Real.sin a^n))=1:=by
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hP:=measurePreserving_sphericalRotationDistance n b y
  have hM:∫ a,k a ∂meridianRadiusProbability V n=1:=by
    rw [←hP.map_eq,integral_map hP.measurable.aemeasurable hkm.aestronglyMeasurable]
    exact hm
  have hd:Measurable (fun a:ℝ=>ENNReal.ofReal (sphericalRadialAreaRatio V n)*ENNReal.ofReal (Real.sin a^n)):=
    measurable_const.mul (Real.continuous_sin.pow n).measurable.ennreal_ofReal
  rw [meridianRadiusProbability,integral_withDensity_eq_integral_toReal_smul hd
    (ae_of_all _ fun _=>ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)] at hM
  rw [intervalIntegral.integral_of_le pi_pos.le,integral_Ioc_eq_integral_Ioo]
  refine (integral_congr_ae ?_).trans hM
  filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioo] with a ha
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sphericalRadialAreaRatio_pos n).le,
    ENNReal.toReal_ofReal (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨ha.1.le,ha.2.le⟩) _),smul_eq_mul,mul_comm]

end YauGap.Rotation
