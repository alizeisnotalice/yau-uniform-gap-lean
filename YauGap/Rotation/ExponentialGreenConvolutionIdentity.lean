module
public import YauGap.Rotation.ExponentialGreenCompactSource
public import YauGap.Rotation.ExponentialGreenDistributionUniqueness
public import YauGap.Rotation.ExponentialGreenAverageProduct

@[expose] public noncomputable section
open MeasureTheory Set Metric Real Filter MeasureTheory.Measure
open YauGap.Geometry YauGap.Hodge YauGap.Limit
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

theorem sphereGlobalGreen_distribution (y:S) {φ:V→ℝ} (hφ:ContDiff ℝ ∞ φ):
    (∫ x,sphereGlobalGreenKernel y x*(-roundLaplacian φ x)∂ρ)=
      φ y-∫ x:S,φ x∂ρ:=by
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  obtain ⟨v,hv,hyv⟩:=exists_referenceSphericalTangent n b y
  let ν:=compactHaarProbability (orthogonalStabilizer (y:V))
  have hk:IntegrableOn (fun a:ℝ=>(1:ℝ)*(sphericalRadialAreaRatio V n*Real.sin a^n)) (Icc 0 π):=by
    have hc:Continuous (fun a:ℝ=>(1:ℝ)*(sphericalRadialAreaRatio V n*Real.sin a^n)):=
      continuous_const.mul (continuous_const.mul (Real.continuous_sin.pow n))
    exact hc.integrableOn_Icc
  have hMass:(∫ a in 0..π,(1:ℝ)*(sphericalRadialAreaRatio V n*Real.sin a^n))=1:=by
    simpa only [one_mul] using sphericalRadialAreaRatio_integral n b y
  have H:=radialSourcePotential_distribution y hv hyv (ν:=ν) (k:=fun _=>1) measurable_const hk
    (fun _ _=>zero_le_one) hMass hφ
  rw [radialSourcePotential_eq_global] at H
  simpa only [sphereGlobalGreenKernel,one_mul] using H

/-- Identification of the localized Green with the difference of the true
global Green and the true density-convolved Green, up to its unavoidable
normalizing mean. No receiver PDE is assumed. -/
theorem sphereCompactGreen_convolution_ae (y:S) {v:V} (hv:‖v‖=1) (hyv:⟪(y:V),v⟫_ℝ=0)
    {ν:Measure (orthogonalStabilizer (y:V))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    {k:ℝ→ℝ} (hkm:Measurable k) {t C:ℝ} (ht:0<t) (htπ:t≤π/2) (hC:0≤C)
    (hKb:∀ a∈Icc 0 π,0≤k a ∧ k a≤C)
    (hSupp:∀ a∈Icc t π,k a=0)
    (hk:IntegrableOn (fun a=>k a*(sphericalRadialAreaRatio V n*Real.sin a^n)) (Icc 0 π))
    (hMass:(∫ a in 0..π,k a*(sphericalRadialAreaRatio V n*Real.sin a^n))=1)
    (haMass:∫ x:S,k (sphericalRotationDistance y x) ∂ρ=1)
    (hKI:Integrable (fun x:S=>radialCompactGreen n (sphericalRadialAreaRatio V n) t k
      (sphericalRotationDistance y x)) ρ):
    (fun x=>sphereGlobalGreenKernel y x-
      sphereGlobalGreenAverage (fun z=>k (sphericalRotationDistance y z)) x)=ᵐ[ρ]
      (fun x=>radialCompactGreen n (sphericalRadialAreaRatio V n) t k (sphericalRotationDistance y x)-
        ∫ z:S,radialCompactGreen n (sphericalRadialAreaRatio V n) t k
          (sphericalRotationDistance y z)∂ρ) := by
  let a (x:S):ℝ:=k (sphericalRotationDistance y x)
  let K (x:S):ℝ:=radialCompactGreen n (sphericalRadialAreaRatio V n) t k
      (sphericalRotationDistance y x)
  have ham:Measurable a:=hkm.comp (Real.continuous_arccos.comp
    (continuous_const.inner continuous_subtypeVal)).measurable
  have hab(x:S):‖a x‖≤C:=by
    have h:=hKb (sphericalRotationDistance y x) ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  let H (x:S):ℝ:=sphereGlobalGreenKernel y x-sphereGlobalGreenAverage a x-K x
  have hH:Integrable H ρ:=((sphereGlobalGreenKernel_L1 y).1.sub
    (sphereGlobalGreenAverage_integrable ham hC hab)).sub hKI
  have hTest (φ:SmoothSphereTests n):(∫ x,H x*(-roundLaplacian φ.val x) ∂ρ)=0:=by
    have hφ:ContDiff ℝ ∞ φ.val:=φ.property
    let f (x:S):ℝ:=-roundLaplacian φ.val x
    let g (x:S):ℝ:=φ.val x
    have hf:Continuous f:=((continuous_roundLaplacian hφ).comp continuous_subtypeVal).neg
    have hg:Continuous g:=hφ.continuous.comp continuous_subtypeVal
    letI:CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    obtain ⟨B,hB⟩:=isCompact_univ.bddAbove_image (f:=fun x:S=>‖f x‖) hf.norm.continuousOn
    have hfb(x:S):‖f x‖≤max 0 B:=(hB (mem_image_of_mem _ (mem_univ _))).trans (le_max_right _ _)
    obtain ⟨D,hD⟩:=isCompact_univ.bddAbove_image (f:=fun x:S=>‖g x‖) hg.norm.continuousOn
    have hgb(x:S):‖g x‖≤max 0 D:=(hD (mem_image_of_mem _ (mem_univ _))).trans (le_max_right _ _)
    have haI:Integrable a ρ:=Integrable.of_bound ham.aestronglyMeasurable C (ae_of_all _ hab)
    have hAf:Integrable (fun x=>sphereGlobalGreenKernel y x*f x) ρ:=
      (sphereGlobalGreenKernel_L1 y).1.mul_bdd hf.aestronglyMeasurable (ae_of_all _ hfb)
    have hBf:Integrable (fun x=>sphereGlobalGreenAverage a x*f x) ρ:=
      (sphereGlobalGreenAverage_integrable ham hC hab).mul_bdd hf.aestronglyMeasurable (ae_of_all _ hfb)
    have hKf:Integrable (fun x=>K x*f x) ρ:=hKI.mul_bdd hf.aestronglyMeasurable (ae_of_all _ hfb)
    have h1:=sphereGlobalGreen_distribution y hφ
    have h2:=sphereGlobalGreenAverage_pair ham hf.measurable hC (le_max_left _ _) hab hfb
    have h2a:(∫ x,sphereGlobalGreenAverage a x*f x∂ρ)=
        (∫ x,a x*g x∂ρ)-(∫ x,g x∂ρ):=by
      rw [h2]
      have H (z:S):(∫ x,sphereGlobalGreenKernel z x*f x ∂ρ)=g z-(∫ x,g x∂ρ):=
        sphereGlobalGreen_distribution z hφ
      simp_rw [H,mul_sub]
      rw [integral_sub (haI.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hgb))
        (haI.mul_const _),integral_mul_const,haMass,one_mul]
    have h3:=radialSourcePotential_distribution y hv hyv (ν:=ν) hkm hk
      (fun a ha=>(hKb a ha).1) hMass hφ
    rw [radialSourcePotential_eq_compact ht htπ hk hSupp] at h3
    change (∫ x,K x*f x∂ρ)=φ.val y-(∫ x,a x*g x∂ρ) at h3
    change (∫ x,H x*f x∂ρ)=0
    simp only [H,sub_mul]
    have hAB:Integrable (fun x:S=>sphereGlobalGreenKernel y x*f x-sphereGlobalGreenAverage a x*f x) ρ:=
      hAf.sub hBf
    rw [integral_sub hAB hKf,integral_sub hAf hBf,h2a,h3]
    change _=0
    rw [show (∫ x,sphereGlobalGreenKernel y x*f x∂ρ)=φ.val y-(∫ x,g x∂ρ) from h1]
    ring
  have hLap (φ:SmoothSphereTests n):(∫ x,H x*roundLaplacian φ.val x ∂ρ)=0:=by
    have h:=hTest φ
    simp only [mul_neg,integral_neg,neg_eq_zero] at h
    exact h
  have hconst:=sphere_L1_distributional_constant hH hLap
  have he:(∫ x,H x∂ρ)=-(∫ x,K x∂ρ):=by
    simp only [H]
    have hsub:Integrable (fun x:S=>sphereGlobalGreenKernel y x-sphereGlobalGreenAverage a x) ρ:=
      (sphereGlobalGreenKernel_L1 y).1.sub (sphereGlobalGreenAverage_integrable ham hC hab)
    have hKI':Integrable K ρ:=hKI
    rw [integral_sub hsub hKI',
      integral_sub (sphereGlobalGreenKernel_L1 y).1 (sphereGlobalGreenAverage_integrable ham hC hab),
      sphereGlobalGreenAverage_mean ham hC hab haMass y,sub_self,zero_sub]
  filter_upwards [hconst] with x hx
  change H x=∫ z,H z∂ρ at hx
  rw [he] at hx
  change sphereGlobalGreenKernel y x-sphereGlobalGreenAverage a x=
      K x-(∫ z,K z∂ρ)
  dsimp only [H] at hx
  linarith

end YauGap.Rotation
