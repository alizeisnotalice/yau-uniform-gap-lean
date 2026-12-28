module
public import YauGap.Rotation.ExponentialGreenRadialScalar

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

def radialSourceFlux (n:ℕ) (k:ℝ→ℝ) (l:ℝ):ℝ:=
  ∫ a in π..(max 0 (min π l)), k a*(sphericalRadialAreaRatio (LocalAmbient n) n * Real.sin a^n)

theorem radialSourceFlux_eq (n:ℕ) (k:ℝ→ℝ) {l:ℝ} (hl:l∈Icc 0 π):
    radialSourceFlux n k l=∫ a in π..l,k a*(sphericalRadialAreaRatio (LocalAmbient n) n*Real.sin a^n):=by
  simp [radialSourceFlux,min_eq_right hl.2,max_eq_right hl.1]

theorem radialSourceFlux_continuous {k:ℝ→ℝ}
    (hk:IntegrableOn (fun a=>k a*(sphericalRadialAreaRatio V n*Real.sin a^n)) (Icc 0 π)):
    Continuous (radialSourceFlux n k):=by
  have hI:IntervalIntegrable (fun a=>k a*(sphericalRadialAreaRatio V n*Real.sin a^n))
      volume 0 π:=by
    apply IntegrableOn.intervalIntegrable
    simpa [uIcc_of_le pi_pos.le] using hk
  have hC:ContinuousOn (fun l=>∫ a in π..l,k a*(sphericalRadialAreaRatio V n*Real.sin a^n)) (Icc 0 π):=by
    have H:=(hI.absolutelyContinuousOnInterval_intervalIntegral (c:=π) right_mem_uIcc).continuousOn
    rwa [uIcc_of_le pi_pos.le] at H
  have hClamp:Continuous (fun l:ℝ=>max 0 (min π l)):=continuous_const.max (continuous_const.min continuous_id)
  exact hC.comp_continuous hClamp (fun l=>⟨le_max_left _ _,max_le pi_pos.le (min_le_left _ _)⟩)

theorem radialSourceFlux_bound {k:ℝ→ℝ}
    (hk:IntegrableOn (fun a=>k a*(sphericalRadialAreaRatio V n*Real.sin a^n)) (Icc 0 π))
    (hk0:∀ a∈Icc 0 π,0≤k a)
    (hMass:(∫ a in 0..π,k a*(sphericalRadialAreaRatio V n*Real.sin a^n))=1)
    {l:ℝ} (hl:l∈Ioo 0 π):
    |radialSourceFlux n k l|≤1:=by
  let d (a:ℝ):ℝ:=sphericalRadialAreaRatio V n*Real.sin a^n
  have hI:IntervalIntegrable (fun a=>k a*d a) volume 0 π:=by
    apply IntegrableOn.intervalIntegrable
    simpa [d,uIcc_of_le pi_pos.le] using hk
  have hN:∀ a∈Icc 0 π,0≤k a*d a:=fun a ha=>mul_nonneg (hk0 a ha)
    (mul_nonneg (sphericalRadialAreaRatio_pos n).le (pow_nonneg (Real.sin_nonneg_of_mem_Icc ha) _))
  rw [radialSourceFlux_eq n k ⟨hl.1.le,hl.2.le⟩]
  change |∫ a in π..l,k a*d a|≤1
  rw [intervalIntegral.integral_symm l π,abs_neg,abs_of_nonneg
    (intervalIntegral.integral_nonneg hl.2.le fun a ha=>hN a ⟨hl.1.le.trans ha.1,ha.2⟩)]
  exact (intervalIntegral.integral_mono_interval hl.1.le hl.2.le le_rfl
    (ae_restrict_of_forall_mem measurableSet_Ioc fun a ha=>hN a ⟨ha.1.le,ha.2⟩) hI).trans_eq hMass

def radialSourcePotential (n:ℕ) (k:ℝ→ℝ):ℝ→ℝ:=
  greenFluxPrimitive n (sphericalRadialAreaRatio (LocalAmbient n) n) (radialSourceFlux n k)

/-- The actual source is the normalized radial density on the physical sphere.
No postulated equation for the potential occurs in this theorem. -/
theorem radialSourcePotential_distribution (y:S) {v:V} (hv:‖v‖=1) (hyv:⟪(y:V),v⟫_ℝ=0)
    {ν:Measure (orthogonalStabilizer (y:V))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    {k:ℝ→ℝ} (hkm:Measurable k)
    (hk:IntegrableOn (fun a=>k a*(sphericalRadialAreaRatio V n*Real.sin a^n)) (Icc 0 π))
    (hk0:∀ a∈Icc 0 π,0≤k a)
    (hMass:(∫ a in 0..π,k a*(sphericalRadialAreaRatio V n*Real.sin a^n))=1)
    {φ:V→ℝ} (hφ:ContDiff ℝ ∞ φ):
    (∫ x:S,radialSourcePotential n k (sphericalRotationDistance y x)*
      (-roundLaplacian φ x) ∂sphericalProbability V)=
      φ y-(∫ x:S,k (sphericalRotationDistance y x)*φ x ∂sphericalProbability V):=by
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  letI:=capBoundaryShell_transverse_nontrivial y hv hyv
  let d (a:ℝ):ℝ:=sphericalRadialAreaRatio V n*Real.sin a^n
  let P (p:ℝ×ST y):S:=meridianSpherePoint y p.1 p.2
  let M:=meridianProductVolume y
  let g (x:S):ℝ:=k (sphericalRotationDistance y x)*φ x
  have hg:Measurable g:=(hkm.comp
    (Real.continuous_arccos.comp (continuous_const.inner continuous_subtypeVal)).measurable).mul
    (hφ.continuous.comp continuous_subtypeVal).measurable
  obtain ⟨C,hC⟩:=(isCompact_sphere (0:V) 1).bddAbove_image (f:=fun x=>‖φ x‖) hφ.continuous.norm.continuousOn
  have hCb (p:ℝ×ST y):‖φ (P p)‖≤max 0 C:=(hC (mem_image_of_mem _ (P p).property)).trans (le_max_right _ _)
  have hD:Continuous d:=continuous_const.mul (Real.continuous_sin.pow _)
  have hQ:(fun p:ℝ×ST y=>d p.1*g (P p))=ᵐ[M] fun p=>k p.1*d p.1*φ (P p):=by
    filter_upwards [ae_meridianProductVolume_radius y] with p hp
    have hAngle:sphericalRotationDistance y (P p)=p.1:=
      arccos_inner_planarArc (mem_sphere_zero_iff_norm.mp y.property)
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (p.2:T y).property) ⟨hp.1.le,hp.2.le⟩
    simp only [g,hAngle]
    ring
  have hK:Integrable (fun a=>k a*d a) (volume.restrict (Ioo 0 π)):=hk.mono_set Ioo_subset_Icc_self
  have hKp := hK.comp_fst (ν:=sphericalProbability (T y))
  have hI:Integrable (fun p:ℝ×ST y=>k p.1*d p.1*φ (P p)) M:=
    hKp.mul_bdd ((hφ.continuous.comp continuous_subtypeVal).comp
      (continuous_meridianSpherePoint y)).aestronglyMeasurable (ae_of_all _ hCb)
  obtain ⟨_,hgi⟩:=integral_sphericalProbability_meridian n b y hv hyv (ν:=ν) hg (hI.congr hQ.symm)
  have hG:(∫ x:S,g x ∂sphericalProbability V)=∫ w:ST y,(∫ a in Ioo 0 π,
      k a*d a*φ (P (a,w)))∂sphericalProbability (T y):=by
    rw [hgi,←integral_prod_symm _ (hI.congr hQ.symm),←integral_prod_symm _ hI]
    exact integral_congr_ae hQ
  rw [radialSourcePotential,radialGreenScalar_IBP y hv hyv (ν:=ν)
      (radialSourceFlux_continuous hk).measurable (radialSourceFlux_continuous hk).continuousOn
      zero_le_one (fun _ ha=>radialSourceFlux_bound hk hk0 hMass ha) hφ]
  change _=φ y-(∫ x:S,g x ∂sphericalProbability V)
  rw [hG]
  have hIin:Integrable (fun w:ST y=>∫ a in Ioo 0 π,k a*d a*φ (P (a,w)))
      (sphericalProbability (T y)):=hI.integral_prod_right
  have hc:(∫ _ : ST y,φ y ∂sphericalProbability (T y))=φ y:=by
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  rw [←hc,←integral_sub (integrable_const _) hIin]
  apply integral_congr_ae
  refine ae_of_all _ fun w=>?_
  let h (a:ℝ):ℝ:=φ (planarArc (y:V) (w:T y) a)
  have hAC:=meridian_test_absolutelyContinuous (y:V) (w:T y) (hφ.of_le (by simp)) π
  have H:=greenFluxPrimitive_tail_weak n (sphericalRadialAreaRatio_pos (F:=V) n) hk hAC
  have hflux : (∫ a in Ioo 0 π,radialSourceFlux n k a*deriv h a)=
      ∫ a in Ioo 0 π,deriv (greenFluxPrimitive n (sphericalRadialAreaRatio V n)
        (fun l=>∫ a in π..l,k a*d a)) a*d a*deriv h a:=by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro a ha
    have hab:ContinuousOn (fun l=>∫ a in π..l,k a*d a) (Ioo 0 π):=by
      have Hf:=radialSourceFlux_continuous hk
      apply Hf.continuousOn.congr
      intro a ha
      exact (radialSourceFlux_eq n k ⟨ha.1.le,ha.2.le⟩).symm
    change radialSourceFlux n k a*deriv h a =
      deriv (greenFluxPrimitive n (sphericalRadialAreaRatio V n) (fun l=>∫ z in π..l,k z*d z)) a *
        d a * deriv h a
    rw [(greenFluxPrimitive_hasDerivAt n (sphericalRadialAreaRatio_pos (F:=V) n) hab ha).deriv,
      div_mul_cancel₀ _ (mul_pos (sphericalRadialAreaRatio_pos n)
        (pow_pos (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2) _)).ne',
      radialSourceFlux_eq n k ⟨ha.1.le,ha.2.le⟩]
  change (∫ a in Ioo 0 π,radialSourceFlux n k a*deriv h a)=_
  rw [hflux]
  dsimp only at H
  rw [hMass, mul_one,intervalIntegral.integral_of_le pi_pos.le,integral_Ioc_eq_integral_Ioo] at H
  simpa [h,planarArc_zero,P,d] using H

end YauGap.Rotation
