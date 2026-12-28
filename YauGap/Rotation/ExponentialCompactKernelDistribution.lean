module
public import YauGap.Rotation.ExponentialGreenShortIdentity
public import YauGap.Rotation.ExponentialRadialProfile

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

/-- A single radial compact kernel works simultaneously for every actual
source and receiver. The dimension controls the support, size and total
volume, while the distribution identity uses the exact normalized Haar. -/
theorem exists_universal_compact_kernel_distribution (hn:2≤n)
    (μ:Measure G)[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    (ν:Measure (orthogonalStabilizer (a:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν]:
    ∃ δ C:ℝ,0<δ∧0<C∧∀ t:ℝ,0<t→t<δ→
      let K:=radialCompactGreen n (sphericalRadialAreaRatio V n) t (shortHaarKernel μ ν w t)
      Measurable K ∧ (∀ l,0≤K l) ∧ (∀ l, t≤l→K l=0) ∧
      (∀ l∈Ioo 0 t,K l≤C*l^(1-(n:ℝ))) ∧
      (∀ y:S, Integrable (fun x:S=>K (sphericalRotationDistance y x)) ρ ∧
        ∫x:S,K (sphericalRotationDistance y x)∂ρ≤C*t^2 ∧
        ∀ {φ:V→ℝ},ContDiff ℝ ∞ φ→
          (∫x:S,K (sphericalRotationDistance y x)*(-roundLaplacian φ x)∂ρ)=
            φ y-∫U:G,φ (rotationEvaluation y U)∂shortHaarProbability μ t):=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  obtain ⟨δB,m,_,hδB,hm,_,hBall⟩:=shortRotationBall_haar_mass n e (μ:=μ)
  obtain ⟨δK,_,CK,_,_,hδK,_,hCK,_,_,hKb⟩:=shortHaarKernel_uniform n hn
  obtain ⟨δG,CG,hδG,hCG,hG⟩:=shortHaar_globalGreen_compact n hn μ
  obtain ⟨δS,CS,hδS,hCS,hS⟩:=radialCompactGreen_shortHaarKernel_bounds n hn
  let weight:=sphericalRadialAreaRatio V n
  let δ:=min δB (min δK (min δG (min δS (Real.pi/2))))
  let C:=max CG (CS/((n:ℝ)-1))
  refine ⟨δ,C,?_,hCG.trans_le (le_max_left _ _),?_⟩
  · exact lt_min hδB (lt_min hδK (lt_min hδG (lt_min hδS Real.pi_div_two_pos)))
  intro t ht htδ
  have htB:t<δB:=htδ.trans_le (min_le_left _ _)
  have htK:t<δK:=htδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htG:t<δG:=htδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htS:t<δS:=htδ.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have htπ:t≤Real.pi/2:=htδ.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hB:= (hBall t ht htB).1
  have hB₀:μ (shortRotationBall V t)≠0:=by
    intro h
    have H:= (hBall t ht htB).2.1
    rw [h,ENNReal.toReal_zero] at H
    exact (mul_pos hm (pow_pos ht _)).not_ge H
  let k:=shortHaarKernel μ ν w t
  let K:=radialCompactGreen n weight t k
  have hy:‖(a:V)‖=1:=mem_sphere_zero_iff_norm.mp a.property
  have hkm:Measurable k:=measurable_shortHaarKernel_radius (v:=w) μ ν hB
  have hbds(r:ℝ)(hr:r∈Icc 0 Real.pi):0≤k r∧k r≤CK/t^(n+1)*edgeWeight n (r/t):=by
    refine ⟨by unfold k shortHaarKernel;positivity,?_⟩
    calc
      k r≤CK*(edgeWeight n (r/t)/t^(n+1)):=(hKb e hy hw haw (μ:=μ) (ν:=ν) ht htK hr.1 hr.2).2.1
      _=_:=by ring
  have hk0(r:ℝ)(hr:r∈Icc 0 Real.pi):0≤k r∧k r≤CK/t^(n+1):=
    ⟨(hbds r hr).1,(hbds r hr).2.trans
      (mul_le_of_le_one_right (div_nonneg hCK.le (pow_nonneg ht.le _)) (edgeWeight_le_one n (div_nonneg hr.1 ht.le)))⟩
  have hSupp(r:ℝ)(hr:r∈Icc t Real.pi):k r=0:=by
    have hE:edgeWeight n (r/t)=0:=by
      rw [edgeWeight,max_eq_right (sub_nonpos.mpr ((one_le_div ht).mpr hr.1)),
        Real.zero_rpow (show (n:ℝ)*(n+1)/4≠0 by positivity)]
    exact le_antisymm ((hbds r ⟨ht.le.trans hr.1,hr.2⟩).2.trans_eq (by rw [hE,mul_zero]))
      (hbds r ⟨ht.le.trans hr.1,hr.2⟩).1
  have hInt:IntegrableOn (fun r=>k r*(weight*Real.sin r^n)) (Icc 0 Real.pi):=by
    haveI:IsFiniteMeasure ((volume:Measure ℝ).restrict (Icc 0 Real.pi)):=⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter];exact isCompact_Icc.measure_lt_top⟩
    apply Integrable.of_bound (hkm.mul (continuous_const.mul (Real.continuous_sin.pow n)).measurable).aestronglyMeasurable (CK/t^(n+1)*weight)
    filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Icc] with r hr
    have hnS:0≤Real.sin r:=Real.sin_nonneg_of_mem_Icc hr
    change ‖k r*(weight*Real.sin r^n)‖≤CK/t^(n+1)*weight
    rw [norm_mul,Real.norm_of_nonneg (hk0 r hr).1,Real.norm_of_nonneg (mul_nonneg (sphericalRadialAreaRatio_pos n).le (pow_nonneg hnS _))]
    exact mul_le_mul (hk0 r hr).2 (mul_le_of_le_one_right (sphericalRadialAreaRatio_pos n).le
      (pow_le_one₀ hnS (Real.sin_le_one r))) (mul_nonneg (sphericalRadialAreaRatio_pos n).le (pow_nonneg hnS _))
      (div_nonneg hCK.le (pow_nonneg ht.le _))
  haveI:IsMulRightInvariant μ:=orthogonalStabilizer_haar_rightInvariant (0:V) μ
  have haEq:(fun x:S=>k (sphericalRotationDistance a x))=sphericalShortHaarKernel μ ν w t:=funext fun x=>(sphericalShortHaarKernel_eq_radialProfile a x hw haw hB μ ν).symm
  have haMass:(∫x:S,k (sphericalRotationDistance a x)∂ρ)=1:=by
    rw [haEq]
    exact sphericalShortHaarKernel_mass a hw haw (μ:=μ) (ν:=ν) hB hB₀
  have hMass:(∫r in 0..Real.pi,k r*(weight*Real.sin r^n))=1:=radialSource_mass_of_spherical a hkm haMass
  have hKsrc:radialSourcePotential n k=K:=radialSourcePotential_eq_compact ht htπ hInt hSupp
  have hKm:Measurable K:=by
    rw [←hKsrc]
    exact greenFluxPrimitive_measurable n (sphericalRadialAreaRatio_pos n) (radialSourceFlux_continuous hInt).continuousOn
  have hSall:=hS e hy hw haw (μ:=μ) (ν:=ν) («ω»:=weight) (sphericalRadialAreaRatio_pos n) ht htS hB
  refine ⟨hKm,?_,hSall.2.1,?_,?_⟩
  · intro l
    by_cases hl:l∈Ioo 0 t
    · exact (hSall.1 l hl).1
    · by_cases h0:0<l
      · rw [hSall.2.1 l (le_of_not_gt fun hlt=>hl ⟨h0,hlt⟩)]
      · simp [K,radialCompactGreen,h0]
  · intro l hl
    exact ((hSall.1 l hl).2.1).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hl.1.le _))
  intro y
  obtain ⟨v,hv,hyv⟩:=exists_referenceSphericalTangent n e y
  let ν':=compactHaarProbability (orthogonalStabilizer (y:V))
  obtain ⟨R,hRa,hRw⟩:=exists_isometry_map_orthonormal_pair (LinearIsometryEquiv.refl ℝ V) hy hw haw
      (mem_sphere_zero_iff_norm.mp y.property) hv hyv
  have hkEq:k=shortHaarKernel μ ν' v t:=by
    funext l
    exact (shortHaar_conjugacy R hRa hRw (μ:=μ) (μ':=μ) (ν:=ν) (ν':=ν') hB
      (measurableSet_shortFiberSection hB)).1
  have hK' := hG y hv hyv (ν:=ν') ht htG
  dsimp only at hK'
  rw [←hkEq] at hK'
  refine ⟨hK'.1,hK'.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),?_⟩
  intro φ hφ
  have H:=radialSourcePotential_distribution y hv hyv (ν:=ν') hkm hInt (fun r hr=>(hk0 r hr).1) hMass hφ
  rw [hKsrc] at H
  have he:(∫x:S,k (sphericalRotationDistance y x)*φ x∂ρ)=∫U:G,φ (rotationEvaluation y U)∂shortHaarProbability μ t:=by
    have he:(∫x:S,k (sphericalRotationDistance y x)*φ x∂ρ)=∫x:S,sphericalShortHaarKernel μ ν' v t x*φ x∂ρ:=by
      apply integral_congr_ae
      exact ae_of_all _ fun x=>by
        change k (sphericalRotationDistance y x)*φ x=_
        rw [hkEq,←sphericalShortHaarKernel_eq_radialProfile y x hv hyv hB μ ν']
    exact he.trans (integral_shortHaar_density y hv hyv (μ:=μ) (ν:=ν') hB hB₀ (hφ.continuous.comp continuous_subtypeVal).measurable)
  rwa [he] at H

end YauGap.Rotation
