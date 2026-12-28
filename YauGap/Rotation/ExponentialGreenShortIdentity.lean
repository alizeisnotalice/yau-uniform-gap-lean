module
public import YauGap.Rotation.ExponentialGreenPointwise
public import YauGap.Rotation.ExponentialGreenWeakSphere

@[expose] public noncomputable section
open Set Filter Metric Real MeasureTheory MeasureTheory.Measure
open YauGap.Geometry YauGap.Hodge
open scoped Topology InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V
local notation "G" => orthogonalStabilizer (0:V)

/-- Actual inverse-ball orientation of the global Green average: the
source-rotation and receiver-rotation laws are the same. -/
theorem sphereGlobalGreen_rotate_symm (y x:S) (U:G):
    sphereGlobalGreenKernel (rotationEvaluation y U) x =
      sphereGlobalGreenKernel y (rotationEvaluation x U⁻¹):=by
  let e:=Unitary.linearIsometryEquiv U.1
  have h1 : (rotationEvaluation y U:V)=e (y:V):=rfl
  have h2 : (rotationEvaluation x U⁻¹:V)=e.symm (x:V):=rfl
  unfold sphereGlobalGreenKernel sphericalRotationDistance
  rw [h1,h2]
  congr 2
  calc
    ⟪e (y:V),(x:V)⟫_ℝ=⟪e (y:V),e (e.symm (x:V))⟫_ℝ := by rw [e.apply_symm_apply]
    _=⟪(y:V),e.symm (x:V)⟫_ℝ:=e.inner_map_map _ _

/-- The sharp short-ball Green difference is the genuine compact radial
kernel after its spatial mean is removed. No assumed Green representation
or smooth group-density approximation. Pointwise for every nonpolar pair. -/
theorem shortHaar_globalGreen_compact (n:ℕ) (hn:2≤n)
    (μ:Measure (orthogonalStabilizer (0:LocalAmbient n))) [IsHaarMeasure μ] [IsProbabilityMeasure μ]:
    ∃ δ C:ℝ,0<δ∧0<C∧ ∀ (y:RoundSphere n) {v:LocalAmbient n},‖v‖=1→⟪(y:LocalAmbient n),v⟫_ℝ=0→
      ∀ {ν:Measure (orthogonalStabilizer (y:LocalAmbient n))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
        {t:ℝ},0<t→t<δ→
        let k:=shortHaarKernel μ ν v t
        let K(x:RoundSphere n):ℝ:=radialCompactGreen n (sphericalRadialAreaRatio (LocalAmbient n) n) t k
          (sphericalRotationDistance y x)
        Integrable K (sphericalProbability (LocalAmbient n)) ∧
        0≤(∫ z,K z ∂sphericalProbability (LocalAmbient n)) ∧
        (∫ z,K z ∂sphericalProbability (LocalAmbient n))≤C*t^2 ∧
        ∀ x:RoundSphere n,sphericalRotationDistance y x∈Ioo 0 π →
          sphereGlobalGreenKernel y x -
            (∫ U,sphereGlobalGreenKernel y (rotationEvaluation x U) ∂shortHaarProbability μ t)
          = K x - ∫ z,K z ∂sphericalProbability (LocalAmbient n) := by
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  obtain ⟨δB,m,_,hδB,hm,_,hBall⟩:=shortRotationBall_haar_mass n b (μ:=μ)
  obtain ⟨δI,hδI,hInv⟩:=normalizedShortHaar_inv b
  obtain ⟨δK,_,CK,_,_,hδK,_,hCK,_,_,hK⟩:=shortHaarKernel_uniform n hn
  let ω:=sphericalRadialAreaRatio (LocalAmbient n) n
  let D:=ω*CK*(π/2)^n/((n:ℝ)-1)
  have hD:0<D:=by
    dsimp [D,ω]
    exact div_pos (mul_pos (mul_pos (sphericalRadialAreaRatio_pos n) hCK) (pow_pos pi_div_two_pos _))
      (sub_pos.mpr (by exact_mod_cast (show 1<n by omega)))
  refine ⟨min δB (min δI (min δK (π/2))),D,
    lt_min hδB (lt_min hδI (lt_min hδK pi_div_two_pos)),hD,?_⟩
  intro y v hv hyv ν _ _ t ht hδ
  have htB:=hδ.trans_le (min_le_left _ _)
  have htI:=hδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htK:=hδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htπ:t≤π/2:=hδ.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hB:MeasurableSet (shortRotationBall (LocalAmbient n) t):=(hBall t ht htB).1
  have hB₀:μ (shortRotationBall (LocalAmbient n) t)≠0:=by
    intro h
    have H:0< m*t^rotationDim n:=mul_pos hm (pow_pos ht _)
    have H':m*t^rotationDim n≤(μ (shortRotationBall (LocalAmbient n) t)).toReal:=(hBall t ht htB).2.1
    rw [h,ENNReal.toReal_zero] at H'
    exact H.not_ge H'
  haveI : IsMulRightInvariant μ:=orthogonalStabilizer_haar_rightInvariant (0:LocalAmbient n) μ
  let k:=shortHaarKernel μ ν v t
  let K(x:RoundSphere n):ℝ:=radialCompactGreen n ω t k (sphericalRotationDistance y x)
  let a(x:RoundSphere n):ℝ:=k (sphericalRotationDistance y x)
  have hmeas:Measurable k:=measurable_shortHaarKernel_radius (v:=v) μ ν hB
  have hy:‖(y:LocalAmbient n)‖=1:=mem_sphere_zero_iff_norm.mp y.property
  have hbds(r:ℝ)(hr:r∈Icc 0 π):0≤k r∧k r≤CK/t^(n+1)*edgeWeight n (r/t):=by
    refine ⟨by unfold k shortHaarKernel;positivity,?_⟩
    calc
      k r ≤ CK*(edgeWeight n (r/t)/t^(n+1)) :=
        (hK b hy hv hyv (μ:=μ) (ν:=ν) ht htK hr.1 hr.2).2.1
      _ = _ := by ring
  have hk0(r:ℝ)(hr:r∈Icc 0 π):0≤k r∧k r≤CK/t^(n+1):=
    ⟨(hbds r hr).1,(hbds r hr).2.trans
      (mul_le_of_le_one_right (div_nonneg hCK.le (pow_nonneg ht.le _)) (edgeWeight_le_one n (div_nonneg hr.1 ht.le)))⟩
  have hSupp(r:ℝ)(hr:r∈Icc t π):k r=0:=by
    have hE:edgeWeight n (r/t)=0:=by
      rw [edgeWeight,max_eq_right (sub_nonpos.mpr ((one_le_div ht).mpr hr.1)),
        Real.zero_rpow (show (n:ℝ)*(n+1)/4≠0 by positivity)]
    exact le_antisymm ((hbds r ⟨ht.le.trans hr.1,hr.2⟩).2.trans_eq (by rw [hE,mul_zero]))
      (hbds r ⟨ht.le.trans hr.1,hr.2⟩).1
  have hIntegrable:IntegrableOn (fun r=>k r*(ω*Real.sin r^n)) (Icc 0 π):=by
    haveI : IsFiniteMeasure ((volume:Measure ℝ).restrict (Icc 0 π)):=⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact isCompact_Icc.measure_lt_top⟩
    apply Integrable.of_bound (hmeas.mul (continuous_const.mul (Real.continuous_sin.pow n)).measurable).aestronglyMeasurable (CK/t^(n+1)*ω)
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Icc] with r hr
    have hnS:0≤Real.sin r:=Real.sin_nonneg_of_mem_Icc hr
    change ‖k r*(ω*Real.sin r^n)‖≤CK/t^(n+1)*ω
    rw [norm_mul,Real.norm_of_nonneg (hk0 r hr).1,Real.norm_of_nonneg (mul_nonneg (sphericalRadialAreaRatio_pos n).le (pow_nonneg hnS _))]
    exact mul_le_mul (hk0 r hr).2 (mul_le_of_le_one_right (sphericalRadialAreaRatio_pos n).le
      (pow_le_one₀ hnS (Real.sin_le_one r))) (mul_nonneg (sphericalRadialAreaRatio_pos n).le (pow_nonneg hnS _))
      (div_nonneg hCK.le (pow_nonneg ht.le _))
  have haeq:a=sphericalShortHaarKernel μ ν v t:=funext fun x=>
    (sphericalShortHaarKernel_eq_radialProfile y x hv hyv hB μ ν).symm
  have haMass:(∫ x:RoundSphere n,a x∂sphericalProbability (LocalAmbient n))=1:=by
    rw [haeq]
    exact sphericalShortHaarKernel_mass y hv hyv (μ:=μ) (ν:=ν) hB hB₀
  have hMass:(∫ r in 0..π,k r*(ω*Real.sin r^n))=1:=radialSource_mass_of_spherical y hmeas haMass
  have hBnd:=sphericalCompactGreen_mean_bound n hn b y hCK.le ht htπ
    (hIntegrable.mono_set (Icc_subset_Icc_right (htπ.trans (by linarith [pi_pos])))) (fun r hr=>hbds r
      ⟨hr.1,hr.2.trans (htπ.trans (by linarith [pi_pos]))⟩)
  change Integrable K _ ∧ 0≤(∫ z,K z∂_) ∧ _≤D*t^2 ∧ _
  refine ⟨hBnd.1,hBnd.2.1,hBnd.2.2.trans ?_,?_⟩
  · change D*(t^2/2)≤D*t^2
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) hD.le
  intro x hx
  have H:=sphereCompactGreen_convolution_pointwise y hv hyv (ν:=ν) hmeas ht htπ
    (div_nonneg hCK.le (pow_nonneg ht.le _)) hk0 hSupp hIntegrable hMass haMass hBnd.1 hx
  change sphereGlobalGreenKernel y x-sphereGlobalGreenAverage a x=K x-∫ z,K z∂_ at H
  rw [haeq,sphereGlobalGreenAverage_eq_shortHaar y hv hyv (μ:=μ) (ν:=ν) hB hB₀ x] at H
  simp_rw [sphereGlobalGreen_rotate_symm y x] at H
  have hP:=hInv (μ:=μ) ht.le htI hB
  have hF:Measurable (fun U:orthogonalStabilizer (0:LocalAmbient n)=>sphereGlobalGreenKernel y (rotationEvaluation x U)):=
    ((sphericalGlobalGreen_measurable n).comp
      (Real.continuous_arccos.comp (continuous_const.inner continuous_subtypeVal)).measurable).comp
      (measurable_rotationEvaluation x)
  have he:(∫ U,sphereGlobalGreenKernel y (rotationEvaluation x U⁻¹)∂shortHaarProbability μ t)=
     ∫ U,sphereGlobalGreenKernel y (rotationEvaluation x U)∂shortHaarProbability μ t:=by
    change (∫ U,(fun U=>sphereGlobalGreenKernel y (rotationEvaluation x U)) (U⁻¹:orthogonalStabilizer (0:LocalAmbient n))∂shortHaarProbability μ t)=_
    have hmap : Measure.map (Inv.inv:orthogonalStabilizer (0:LocalAmbient n)→_) (shortHaarProbability μ t)=shortHaarProbability μ t:=hP.map_eq
    exact (integral_map (μ:=shortHaarProbability μ t) measurable_inv.aemeasurable hF.aestronglyMeasurable).symm.trans (by rw [hmap])
  rwa [he] at H

end YauGap.Rotation
