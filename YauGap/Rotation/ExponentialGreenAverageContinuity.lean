module
public import YauGap.Rotation.ExponentialGreenApproxL1

@[expose] public noncomputable section
open Set Filter Metric Real MeasureTheory MeasureTheory.Measure
open YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

/-- Actual bounded-density spherical Green convolution has a continuous
representative, namely its genuine pointwise integral. This closes the gap
between the volume-a.e. scalar identity and singular surface receivers. -/
theorem sphereGlobalGreenAverage_continuous {a:S→ℝ} (ha:Measurable a)
    {A:ℝ} (hA:0≤A) (hab:∀ x,‖a x‖≤A):
    Continuous (sphereGlobalGreenAverage a):=by
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  letI : CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let K (j:ℕ) (p:S×S):ℝ:=globalTruncatedRadial n j (sphericalRotationDistance p.1 p.2)
  have hK(j:ℕ):Continuous (K j):=
    (greenTruncatedPotential_C1 n (sphericalRadialAreaRatio_pos n) globalRadialFlux_continuousOn j).continuous.comp
      (Real.continuous_arccos.comp ((continuous_subtypeVal.comp continuous_fst).inner
        (continuous_subtypeVal.comp continuous_snd)))
  let U (j:ℕ) (x:S):ℝ:=∫ z,a z*K j (z,x)∂ρ
  have hU(j:ℕ):Continuous (U j):=by
    obtain ⟨B,hB⟩:=isCompact_univ.bddAbove_image (f:=fun p:S×S=>‖K j p‖) (hK j).norm.continuousOn
    have hb(p:S×S):‖K j p‖≤max 0 B:=(hB (mem_image_of_mem _ (mem_univ _))).trans (le_max_right _ _)
    apply continuous_iff_continuousAt.mpr
    intro x
    change Tendsto (fun x=>∫ z,a z*K j (z,x)∂ρ) (𝓝 x) (𝓝 (∫ z,a z*K j (z,x)∂ρ))
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>A*max 0 B)
    · exact Eventually.of_forall fun x=>(ha.mul ((hK j).comp (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable
    · exact Eventually.of_forall fun x=>ae_of_all _ fun z=>by
        rw [norm_mul]
        exact mul_le_mul (hab z) (hb (z,x)) (norm_nonneg _) hA
    · exact integrable_const _
    · exact ae_of_all _ fun z=>((hK j).comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.const_mul (a z)
  let L (j:ℕ):ℝ:=∫ l,|globalTruncatedRadial n j l-sphericalGlobalGreenRadial V n l|
    ∂meridianRadiusProbability V n
  have hL:Tendsto L atTop (𝓝 0):=globalTruncatedRadial_L1_tendsto
  have hEq(j:ℕ) (x:S):
      (∫ z,|K j (z,x)-sphereGlobalGreenKernel z x| ∂ρ)=L j:=by
    let g(l:ℝ):ℝ:=|globalTruncatedRadial n j l-sphericalGlobalGreenRadial V n l|
    have hC:Continuous (globalTruncatedRadial n j):=
      (greenTruncatedPotential_C1 n (sphericalRadialAreaRatio_pos n) globalRadialFlux_continuousOn j).continuous
    have hgm:Measurable g:=continuous_abs.measurable.comp (hC.measurable.sub (sphericalGlobalGreen_measurable n))
    have hp:=measurePreserving_sphericalRotationDistance n b x
    have he:(fun z:S=>|K j (z,x)-sphereGlobalGreenKernel z x|)=fun z=>g (sphericalRotationDistance x z):=by
      funext z
      simp only [g,K,sphereGlobalGreenKernel,sphericalRotationDistance,real_inner_comm (z:V) (x:V)]
    rw [he]
    change _=∫ l,g l ∂meridianRadiusProbability V n
    rw [←hp.map_eq]
    exact (integral_map hp.measurable.aemeasurable hgm.aestronglyMeasurable).symm
  have hb(j:ℕ) (x:S):dist (U j x) (sphereGlobalGreenAverage a x)≤A*L j:=by
    let Kx(z:S):ℝ:=K j (z,x)
    let Gx(z:S):ℝ:=sphereGlobalGreenKernel z x
    have hG:Integrable Gx ρ:=by
      have he:Gx=sphereGlobalGreenKernel x:=funext fun z=>sphereGlobalGreenKernel_symm z x
      rw [he]
      exact (sphereGlobalGreenKernel_L1 x).1
    have hKx:Continuous Kx:=(hK j).comp (continuous_id.prodMk continuous_const)
    have hKi:Integrable Kx ρ:=hKx.integrable_of_hasCompactSupport isClosed_closure.isCompact
    have hA1:Integrable (fun z=>a z*Kx z) ρ:=hKi.bdd_mul ha.aestronglyMeasurable (ae_of_all _ hab)
    have hA2:Integrable (fun z=>a z*Gx z) ρ:=hG.bdd_mul ha.aestronglyMeasurable (ae_of_all _ hab)
    rw [Real.dist_eq]
    change |(∫ z,a z*Kx z∂ρ)-(∫ z,a z*Gx z∂ρ)|≤_
    rw [←integral_sub hA1 hA2]
    calc
      _≤∫ z,‖a z*Kx z-a z*Gx z‖∂ρ:=by rw [←Real.norm_eq_abs];exact norm_integral_le_integral_norm _
      _≤∫ z,A*|Kx z-Gx z|∂ρ:=integral_mono (hA1.sub hA2).norm ((hKi.sub hG).abs.const_mul _) fun z=>by
        rw [←mul_sub,norm_mul,Real.norm_eq_abs (Kx z-Gx z)]
        exact mul_le_mul_of_nonneg_right (hab z) (abs_nonneg _)
      _=_:=by rw [integral_const_mul,hEq]
  have hUL:TendstoUniformly U (sphereGlobalGreenAverage a) atTop:=by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have hlim : Tendsto (fun j=>A*L j) atTop (𝓝 0):=by simpa using hL.const_mul A
    filter_upwards [hlim (Iio_mem_nhds hε)] with j hj
    change A*L j<ε at hj
    intro x
    rw [dist_comm]
    exact (hb j x).trans_lt hj
  exact hUL.continuous (Eventually.of_forall hU).frequently

/-- Actual cone probability has full support: it is the continuous surjective
image of compact probability Haar under evaluation. -/
theorem sphereProbability_openPos (m:ℕ):
    IsOpenPosMeasure (sphericalProbability (LocalAmbient m)):=by
  let b:=EuclideanSpace.basisFun (Fin (m+2)) ℝ
  let y:RoundSphere m:=⟨b 0,mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 0)⟩
  let μ:=compactHaarProbability (orthogonalStabilizer (0:LocalAmbient m))
  haveI:IsMulRightInvariant μ:=orthogonalStabilizer_haar_rightInvariant (0:LocalAmbient m) μ
  have hC:Continuous (rotationEvaluation y):=
    ((isometry_stabilizerValue (0:LocalAmbient m)).continuous.clm_apply continuous_const).subtype_mk _
  have hS:Function.Surjective (rotationEvaluation y):=fun x=>
    ⟨sphericalRotationRepresentative y (b 1) x,
      rotationEvaluation_sphericalRotationRepresentative y (b.orthonormal.1 1)
        (b.orthonormal.2 Fin.zero_ne_one) x⟩
  have hP:=hC.isOpenPosMeasure_map (μ:=μ) hS
  rwa [rotationEvaluation_haar_map y (b.orthonormal.1 1) (b.orthonormal.2 Fin.zero_ne_one)] at hP

end YauGap.Rotation
