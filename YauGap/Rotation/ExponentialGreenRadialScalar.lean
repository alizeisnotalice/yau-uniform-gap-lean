module
public import YauGap.Rotation.ExponentialGreenScalarC1
public import YauGap.Rotation.ExponentialGreenTruncateSphere
public import YauGap.Rotation.CapBoundaryShellSphere

@[expose] public noncomputable section
open Set Filter Metric Real MeasureTheory MeasureTheory.Measure
open YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "T" y => (ℝ ∙ (y:V))ᗮ
local notation "ST" y => sphere (0:T y) 1

/-- The actual distributional scalar Green pairing reduces to the radial
flux paired with the meridian derivative. It applies to every bounded
continuous flux on the nonpolar interval, including the sharp Haar source. -/
theorem radialGreenScalar_IBP (y:S) {v:V} (hv:‖v‖=1) (hyv:⟪(y:V),v⟫_ℝ=0)
    {ν:Measure (orthogonalStabilizer (y:V))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    {F:ℝ→ℝ} (hFm:Measurable F) (hF:ContinuousOn F (Ioo 0 π))
    {B:ℝ} (hB:0≤B) (hFb:∀ a∈Ioo 0 π,|F a|≤B) {φ:V→ℝ} (hφ:ContDiff ℝ ∞ φ) :
    (∫ x:S, greenFluxPrimitive n (sphericalRadialAreaRatio V n) F
        (sphericalRotationDistance y x) * (-roundLaplacian φ x) ∂sphericalProbability V) =
      ∫ w:ST y,(∫ a in Ioo 0 π,F a * deriv (fun l=>φ (planarArc (y:V) (w:T y) l)) a)
        ∂sphericalProbability (T y) := by
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let weight:=sphericalRadialAreaRatio V n
  have hω:0<weight:=sphericalRadialAreaRatio_pos _
  let d (a:ℝ):ℝ:=weight*Real.sin a^n
  let P (p:ℝ×ST y):S:=meridianSpherePoint y p.1 p.2
  have hP:Continuous P:=continuous_meridianSpherePoint y
  let R (p:ℝ×ST y):V:=planarArcTangent (y:V) (p.2:T y) p.1
  have hR:Continuous R:=by
    unfold R planarArcTangent
    exact ((Real.continuous_sin.comp continuous_fst).neg.smul continuous_const).add
      ((Real.continuous_cos.comp continuous_fst).smul
        ((continuous_subtypeVal.comp continuous_subtypeVal).comp continuous_snd))
  let D (p:ℝ×ST y):ℝ:=fderiv ℝ φ (P p:V) (R p)
  have hD:Continuous D:=((hφ.continuous_fderiv (by simp)).comp
    (continuous_subtypeVal.comp hP)).clm_apply hR
  let L (p:ℝ×ST y):ℝ:=-roundLaplacian φ (P p:V)
  have hL:Continuous L:=((continuous_roundLaplacian hφ).comp (continuous_subtypeVal.comp hP)).neg
  let U (x:V):ℝ:=greenFluxPrimitive n weight F (Real.arccos ⟪(y:V),x⟫_ℝ)
  let Uj (j:ℕ) (x:V):ℝ:=greenTruncatedPotential n weight F j (Real.arccos ⟪(y:V),x⟫_ℝ)
  have hUj (j:ℕ):ContDiff ℝ 1 (Uj j):=greenTruncatedPotential_spherical_C1 n hω hF j _
  let A (p:ℝ×ST y):ℝ:=d p.1*greenFluxPrimitive n weight F p.1*L p
  let Aj (j:ℕ) (p:ℝ×ST y):ℝ:=d p.1*greenTruncatedPotential n weight F j p.1*L p
  let Q (p:ℝ×ST y):ℝ:=F p.1*D p
  let Qj (j:ℕ) (p:ℝ×ST y):ℝ:=greenFluxCutoff j p.1*F p.1*D p
  let M:=meridianProductVolume y
  letI := capBoundaryShell_transverse_nontrivial y hv hyv
  haveI : IsFiniteMeasure M:=meridianProductVolume_isFinite y
  have hy:‖(y:V)‖=1:=mem_sphere_zero_iff_norm.mp y.property
  have hangle (p:ℝ×ST y) (ha:p.1∈Ioo 0 π):
      Real.arccos ⟪(y:V),(P p:V)⟫_ℝ=p.1:=
    arccos_inner_planarArc hy (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (p.2:T y).property)
      ⟨ha.1.le,ha.2.le⟩
  obtain ⟨C,hC⟩:=(isCompact_sphere (0:V) 1).bddAbove_image
    (f:=fun x=>‖roundLaplacian φ x‖) (continuous_roundLaplacian hφ).norm.continuousOn
  obtain ⟨E,hE⟩:=(isCompact_sphere (0:V) 1).bddAbove_image
    (f:=fun x=>‖fderiv ℝ φ x‖) (hφ.continuous_fderiv (by simp)).norm.continuousOn
  have hLb (p:ℝ×ST y):‖L p‖≤max 0 C:=by
    simp only [L,norm_neg]
    exact (hC (mem_image_of_mem _ (P p).property)).trans (le_max_right _ _)
  have hDb (p:ℝ×ST y):‖D p‖≤max 0 E:=by
    have hnorm:‖R p‖=1:=norm_planarArcTangent_eq_one hy
      (mem_sphere_zero_iff_norm.mp p.2.property)
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (p.2:T y).property) p.1
    exact ((ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [hnorm,mul_one])).trans
      ((hE (mem_image_of_mem _ (P p).property)).trans (le_max_right _ _))
  have hd:Continuous d:=continuous_const.mul (Real.continuous_sin.pow _)
  have hAm:Measurable A:=((hd.measurable.comp measurable_fst).mul
    ((greenFluxPrimitive_measurable n hω hF).comp measurable_fst)).mul hL.measurable
  have hAjm (j:ℕ):Measurable (Aj j):=((hd.measurable.comp measurable_fst).mul
    ((greenTruncatedPotential_C1 n hω hF j).continuous.measurable.comp measurable_fst)).mul hL.measurable
  have hQm:Measurable Q:=(hFm.comp measurable_fst).mul hD.measurable
  have hQjm (j:ℕ):Measurable (Qj j):=(((greenFluxCutoff_continuous j).measurable.comp measurable_fst).mul
    (hFm.comp measurable_fst)).mul hD.measurable
  have hAb:∀ᵐ p∂M,‖A p‖≤B*(π/2)*max 0 C:=by
    filter_upwards [ae_meridianProductVolume_radius y] with p hp
    rw [show A p=d p.1*greenFluxPrimitive n weight F p.1*L p from rfl,norm_mul,norm_mul]
    have hdpos:0≤d p.1:=mul_nonneg hω.le (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hp.1.le,hp.2.le⟩) _)
    rw [Real.norm_of_nonneg hdpos,Real.norm_eq_abs (greenFluxPrimitive n weight F p.1),mul_comm (d p.1)]
    exact mul_le_mul (greenFluxPrimitive_weighted_bound n hω hB hp hFb) (hLb p)
      (norm_nonneg _) (mul_nonneg hB pi_div_two_pos.le)
  have hAjb (j:ℕ):∀ᵐ p∂M,‖Aj j p‖≤B*(π/2)*max 0 C:=by
    filter_upwards [ae_meridianProductVolume_radius y] with p hp
    rw [show Aj j p=d p.1*greenTruncatedPotential n weight F j p.1*L p from rfl,norm_mul,norm_mul]
    have hdpos:0≤d p.1:=mul_nonneg hω.le (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hp.1.le,hp.2.le⟩) _)
    rw [Real.norm_of_nonneg hdpos,Real.norm_eq_abs (greenTruncatedPotential n weight F j p.1),mul_comm (d p.1)]
    exact mul_le_mul (greenTruncatedPotential_weighted_bound n hω hB hp hFb j) (hLb p)
      (norm_nonneg _) (mul_nonneg hB pi_div_two_pos.le)
  have hQb:∀ᵐ p∂M,‖Q p‖≤B*max 0 E:=by
    filter_upwards [ae_meridianProductVolume_radius y] with p hp
    rw [show Q p=F p.1*D p from rfl,norm_mul,Real.norm_eq_abs]
    exact mul_le_mul (hFb _ hp) (hDb p) (norm_nonneg _) hB
  have hQjb (j:ℕ):∀ᵐ p∂M,‖Qj j p‖≤B*max 0 E:=by
    filter_upwards [ae_meridianProductVolume_radius y] with p hp
    rw [show Qj j p=greenFluxCutoff j p.1*F p.1*D p from rfl,norm_mul,norm_mul,
      Real.norm_of_nonneg (greenFluxCutoff_bounds j p.1).1,Real.norm_eq_abs (F p.1)]
    exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (greenFluxCutoff_bounds j p.1).2).trans
      (hFb _ hp)) (hDb p) (norm_nonneg _) hB
  have hAI:Integrable A M:=Integrable.of_bound hAm.aestronglyMeasurable _ hAb
  have hAjI (j:ℕ):Integrable (Aj j) M:=Integrable.of_bound (hAjm j).aestronglyMeasurable _ (hAjb j)
  have hQI:Integrable Q M:=Integrable.of_bound hQm.aestronglyMeasurable _ hQb
  have hQjI (j:ℕ):Integrable (Qj j) M:=Integrable.of_bound (hQjm j).aestronglyMeasurable _ (hQjb j)
  have hAL:Tendsto (fun j=>∫ p,Aj j p ∂M) atTop (𝓝 (∫ p,A p ∂M)):=by
    apply tendsto_integral_of_dominated_convergence (fun _=>B*(π/2)*max 0 C)
    · exact fun j=>(hAjm j).aestronglyMeasurable
    · exact integrable_const _
    · exact hAjb
    · filter_upwards [ae_meridianProductVolume_radius y] with p hp
      apply tendsto_const_nhds.congr'
      filter_upwards [greenTruncatedPotential_eventually_eq n (weight:=weight) (F:=F) hp] with j hj
      simp [Aj,A,hj]
  have hQL:Tendsto (fun j=>∫ p,Qj j p ∂M) atTop (𝓝 (∫ p,Q p ∂M)):=by
    apply tendsto_integral_of_dominated_convergence (fun _=>B*max 0 E)
    · exact fun j=>(hQjm j).aestronglyMeasurable
    · exact integrable_const _
    · exact hQjb
    · filter_upwards [ae_meridianProductVolume_radius y] with p hp
      apply tendsto_const_nhds.congr'
      filter_upwards [greenFluxCutoff_eventually_one_uIcc hp] with j hj
      simp [Qj,Q,hj p.1 right_mem_uIcc]
  let g (x:S):ℝ:=U x * (-roundLaplacian φ x)
  have hgm:Measurable g:=((greenFluxPrimitive_measurable n hω hF).comp
      (Real.continuous_arccos.comp (continuous_const.inner continuous_subtypeVal)).measurable).mul
      ((continuous_roundLaplacian hφ).comp continuous_subtypeVal).measurable.neg
  have hAeq:(fun p:ℝ×ST y=>d p.1*g (P p))=ᵐ[M] A:=by
    filter_upwards [ae_meridianProductVolume_radius y] with p hp
    simp only [g,U,A,L,hangle p hp,mul_assoc]
  obtain ⟨_,hgI⟩:=integral_sphericalProbability_meridian n b y hv hyv (ν:=ν) hgm
    (hAI.congr hAeq.symm)
  have hMer : (∫ x:S,g x ∂sphericalProbability V)=∫ p,A p ∂M:=by
    rw [hgI,←integral_prod_symm _ (hAI.congr hAeq.symm)]
    exact integral_congr_ae hAeq
  have hEqj (j:ℕ):(∫ p,Aj j p ∂M)=∫ p,Qj j p ∂M:=by
    let gj (x:S):ℝ:=Uj j x*(-roundLaplacian φ x)
    let kj (x:S):ℝ:=fderiv ℝ (Uj j) x (roundGradient φ x)
    have hgj:Continuous gj:=((hUj j).continuous.comp continuous_subtypeVal).mul
      (((continuous_roundLaplacian hφ).comp continuous_subtypeVal).neg)
    have hGφ:ContDiff ℝ ∞ (roundGradient φ):=contDiff_iff_contDiffAt.mpr
      fun _=>contDiffAt_sphereProjectedGradient_of_contDiffAt hφ.contDiffAt
    have hkj:Continuous kj:=(((hUj j).continuous_fderiv (by norm_num)).comp continuous_subtypeVal).clm_apply
      (hGφ.continuous.comp continuous_subtypeVal)
    have hAeqj:(fun p:ℝ×ST y=>d p.1*gj (P p))=ᵐ[M] Aj j:=by
      filter_upwards [ae_meridianProductVolume_radius y] with p hp
      simp only [gj,Uj,Aj,L,hangle p hp,mul_assoc]
    have hQeqj:(fun p:ℝ×ST y=>d p.1*kj (P p))=ᵐ[M] Qj j:=by
      filter_upwards [ae_meridianProductVolume_radius y] with p hp
      have hw:‖((p.2:T y):V)‖=1:=mem_sphere_zero_iff_norm.mp p.2.property
      have hyw:=Submodule.mem_orthogonal_singleton_iff_inner_right.mp (p.2:T y).property
      have hTan:⟪(P p:V),roundGradient φ (P p)⟫_ℝ=0:=
        inner_sphereProjectedGradient_position (mem_sphere_zero_iff_norm.mp (P p).property)
      have hgeo:=inner_sphericalGradient_radial_meridian hy hw hyw hp
        (greenTruncatedPotential_hasDerivAt n hω hF j p.1) (hφ.differentiable (by simp) _)
      change ⟪sphereProjectedGradient (Uj j) (P p:V),roundGradient φ (P p)⟫_ℝ =
        greenTruncatedFlux n weight F j p.1*deriv (fun a=>φ (planarArc (y:V) (p.2:T y) a)) p.1 at hgeo
      rw [sphereProjectedGradient_inner_of_tangent _ hTan] at hgeo
      have hD':deriv (fun a=>φ (planarArc (y:V) (p.2:T y) a)) p.1=D p:=
        ((hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt p.1
          (hasDerivAt_planarArc (y:V) (p.2:T y) p.1)).deriv
      rw [hD'] at hgeo
      change kj (P p)=greenTruncatedFlux n weight F j p.1*D p at hgeo
      rw [hgeo]
      change d p.1*(greenTruncatedFlux n weight F j p.1*D p)=Qj j p
      have hdpos:0<d p.1:=mul_pos hω (pow_pos (Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2) _)
      unfold d greenTruncatedFlux Qj
      field_simp [hω.ne',pow_ne_zero n (Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne']
    obtain ⟨_,hgi⟩:=integral_sphericalProbability_meridian n b y hv hyv (ν:=ν) hgj.measurable
      (hAjI j |>.congr hAeqj.symm)
    obtain ⟨_,hki⟩:=integral_sphericalProbability_meridian n b y hv hyv (ν:=ν) hkj.measurable
      (hQjI j |>.congr hQeqj.symm)
    have hAA:(∫ x:S,gj x ∂sphericalProbability V)=∫ p,Aj j p ∂M:=by
      rw [hgi,←integral_prod_symm _ (hAjI j |>.congr hAeqj.symm)]
      exact integral_congr_ae hAeqj
    have hQQ:(∫ x:S,kj x ∂sphericalProbability V)=∫ p,Qj j p ∂M:=by
      rw [hki,←integral_prod_symm _ (hQjI j |>.congr hQeqj.symm)]
      exact integral_congr_ae hQeqj
    rw [←hAA,←hQQ]
    have H:=sphereScalarIBP_C1 (hUj j) hφ
    have hGneg:(∫ x:S,gj x ∂sphericalProbability V)=
        -(∫ x:S,Uj j x*roundLaplacian φ x ∂sphericalProbability V):=by
      simp [gj,mul_neg,integral_neg]
    rw [hGneg]
    linarith only [H]
  -- final limit equality and genuine radial meridian expression
  have heq : (∫ p,A p ∂M)=∫ p,Q p ∂M:=tendsto_nhds_unique hAL (hQL.congr (fun j=>(hEqj j).symm))
  change (∫ x:S,g x ∂sphericalProbability V)=_
  rw [hMer,heq]
  change (∫ p,Q p ∂((volume.restrict (Ioo 0 π)).prod (sphericalProbability (T y))))=_
  rw [integral_prod_symm _ hQI]
  apply integral_congr_ae
  refine ae_of_all _ fun w=>?_
  apply setIntegral_congr_fun measurableSet_Ioo
  intro a ha
  change F a*D (a,w)=_
  rw [show D (a,w)=deriv (fun l=>φ (planarArc (y:V) (w:T y) l)) a from
    ((hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a
      (hasDerivAt_planarArc (y:V) (w:T y) a)).deriv.symm]

end YauGap.Rotation
