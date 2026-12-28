module

public import YauGap.Sampling.LocalSphereCapCutoff
public import YauGap.Rotation.CapBoundaryShell
public import YauGap.Rotation.ExponentialSphereHausdorff

@[expose] public section
namespace YauGap.Sampling
set_option maxHeartbeats 1000000

open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Rotation
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

variable {n : ℕ}

noncomputable abbrev localCapTangent {n : ℕ} (p : sphere (0 : E (n+2)) 1) :=
  (ℝ ∙ p.val)ᗮ

noncomputable abbrev localCapTransverse {n : ℕ} (p : sphere (0 : E (n+2)) 1) :=
  sphere (0 : localCapTangent (n:=n) p) 1

noncomputable def localCapMeridian {n : ℕ} (p : sphere (0 : E (n+2)) 1) (τ : ℝ) :
    localCapTransverse (n:=n) p→E (n+2) :=
  fun w=>(meridianSpherePoint p (Real.arccos τ) w).val

theorem measurable_localCapMeridian {n : ℕ} (p : sphere (0 : E (n+2)) 1) (τ : ℝ) :
    Measurable (localCapMeridian p τ) := by
  have hPair : Continuous (fun w : localCapTransverse (n:=n) p=>(Real.arccos τ,w)) :=
    continuous_const.prodMk continuous_id
  have hP : Continuous (Function.uncurry (meridianSpherePoint p)) := continuous_meridianSpherePoint p
  exact (continuous_subtypeVal.comp (hP.comp hPair)).measurable

/-- Actual finite boundary measure of a cap, in the meridian
normalization used by the cap Dirichlet formula. -/
noncomputable def localSphereCapBoundaryMeasure (n : ℕ) (R : ℝ)
    (p : sphere (0 : E (n+2)) 1) : Measure (E (n+2)) :=
  ENNReal.ofReal ((roundVolume n).real univ*sphericalRadialAreaRatio (E (n+2)) n*
    Real.sin (Real.arccos (localSphereCapLevel R))^(n-1)) •
    (sphericalProbability (localCapTangent (n:=n) p)).map (localCapMeridian p (localSphereCapLevel R))

theorem localSphereCapBoundaryMeasure_finite (n : ℕ) (R : ℝ) (p : sphere (0 : E (n+2)) 1)
    [Nontrivial (localCapTangent (n:=n) p)] : IsFiniteMeasure (localSphereCapBoundaryMeasure n R p) := by
  unfold localSphereCapBoundaryMeasure
  let μ:=sphericalProbability (localCapTangent (n:=n) p)
  let : IsFiniteMeasure μ:=inferInstance
  let : IsFiniteMeasure (μ.map (localCapMeridian p (localSphereCapLevel R))) :=
    μ.isFiniteMeasure_map (localCapMeridian p (localSphereCapLevel R))
  refine ⟨?_⟩
  rw [Measure.smul_apply]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem localSphereCapBoundaryMeasure_integral (n : ℕ) (hn : 2≤n) {R : ℝ}
    (hR : 0<R) (hR1 : R≤1) (p : sphere (0 : E (n+2)) 1) [Nontrivial (localCapTangent (n:=n) p)]
    (f : E (n+2)→ℝ) (hf : Measurable f) :
    (∫ y,f y ∂localSphereCapBoundaryMeasure n R p)=
      (roundVolume n).real univ*capBoundaryMass n p (localSphereCapLevel R) (fun y=>f y.val) := by
  have ⟨hτ,hτ1⟩ := localSphereCapLevel_range hR hR1
  have hPos : 0≤(roundVolume n).real univ*sphericalRadialAreaRatio (E (n+2)) n*
    Real.sin (Real.arccos (localSphereCapLevel R))^(n-1) :=
      mul_nonneg (mul_nonneg measureReal_nonneg (sphericalRadialAreaRatio_pos n).le)
        (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)) _)
  have hm := measurable_localCapMeridian p (localSphereCapLevel R)
  unfold localSphereCapBoundaryMeasure
  rw [integral_smul_measure,ENNReal.toReal_ofReal hPos,smul_eq_mul,
    integral_map hm.aemeasurable hf.aestronglyMeasurable]
  unfold capBoundaryMass localCapMeridian
  ring

theorem localSphereCapBoundaryMeasure_support (n : ℕ) (R : ℝ)
    (p : sphere (0 : E (n+2)) 1) [Nontrivial (localCapTangent (n:=n) p)] {τ : ℝ}
    (hτ : τ=localSphereCapLevel R) (hτR : τ∈Icc (-1:ℝ) 1) :
    ∀ᵐ y ∂localSphereCapBoundaryMeasure n R p,
      y∈unitSphere n∧localSphereCapDistance p.val R y=0 := by
  have hm := measurable_localCapMeridian p τ
  unfold localSphereCapBoundaryMeasure
  rw [←hτ]
  apply Measure.ae_smul_measure
  have hMeas : MeasurableSet {y:E (n+2)|y∈unitSphere n∧localSphereCapDistance p.val R y=0} := by
    change MeasurableSet (unitSphere n∩(localSphereCapDistance p.val R)⁻¹' {0})
    exact (isCompact_unitSphere n).measurableSet.inter
      (((innerSL ℝ p.val).continuous.sub continuous_const).measurable (measurableSet_singleton 0))
  apply (ae_map_iff hm.aemeasurable hMeas).2
  exact ae_of_all _ fun w=>by
    unfold localCapMeridian
    constructor
    · exact mem_sphere_zero_iff_norm.mp (meridianSpherePoint p (Real.arccos τ) w).property
    · unfold localSphereCapDistance
      rw [←hτ,meridianSpherePoint_val,inner_pole_planarArc
        (mem_sphere_zero_iff_norm.mp p.property)
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (w : (localCapTangent (n:=n) p)).property),Real.cos_arccos hτR.1 hτR.2,sub_self]

/-- Literal second-derivative shell law in the unnormalized ambient
Hausdorff volume, for an arbitrary continuous representative on the
sphere. No global extension hypothesis is used. -/
theorem localSphereCapBoundaryMeasure_second_limit (n : ℕ) (hn : 2≤n) {R : ℝ}
    (hR : 0<R) (hR1 : R≤1) (p : sphere (0 : E (n+2)) 1) [Nontrivial (localCapTangent (n:=n) p)]
    (t : ℕ→ℝ) (ht : ∀j,0<t j) (ht0 : Tendsto t atTop (𝓝 0))
    (f : E (n+2)→ℝ) (hf : ContinuousOn f (unitSphere n)) :
    Tendsto (fun j=>∫ y,(-localSphereCapDistance p.val R y*
      localSphereCapCutoffDD (t j) (localSphereCapDistance p.val R y))*f y ∂sphereVolume n)
      atTop (𝓝 (∫ y,f y ∂localSphereCapBoundaryMeasure n R p)) := by
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  obtain ⟨v,hv,hpv⟩:=exists_referenceSphericalTangent n b p
  let ν:=compactHaarProbability (orthogonalStabilizer (p.val : E (n+2)))
  let τ:=localSphereCapLevel R
  have ⟨hτ,hτ1⟩:=localSphereCapLevel_range hR hR1
  have hτ0 : -1<τ := (by norm_num : (-1:ℝ)<0).trans hτ
  classical
  let F:=(unitSphere n).piecewise f (fun _=>0)
  have hF : Measurable F:=hf.measurable_piecewise continuousOn_const (isCompact_unitSphere n).measurableSet
  have hEq : EqOn F f (unitSphere n):=fun y hy=>by simp [F,hy]
  have hFs : Continuous (fun y:sphere (0:E (n+2)) 1=>F y.val) := by
    have hh:=hf.congr hEq
    apply hh.comp_continuous continuous_subtypeVal
    exact fun y=>mem_sphere_zero_iff_norm.mp y.property
  have hLim := capBoundaryShell_second_tendsto n (by omega) b p hv hpv (ν:=ν) hτ0 hτ1 ht ht0 hFs
  let L := (roundVolume n).real univ
  have hL : 0<L := roundVolume_mass_pos n
  have hTransfer (j : ℕ) :
      L*(∫ y:sphere (0:E (n+2)) 1,(-localSphereCapDistance p.val R y.val*
        localSphereCapCutoffDD (t j) (localSphereCapDistance p.val R y.val))*F y.val ∂sphericalProbability (E (n+2)))=
      ∫ y,(-localSphereCapDistance p.val R y*localSphereCapCutoffDD (t j) (localSphereCapDistance p.val R y))*f y ∂sphereVolume n := by
    let g:=fun y=>-localSphereCapDistance p.val R y*localSphereCapCutoffDD (t j) (localSphereCapDistance p.val R y)*F y
    have hg : Measurable g := by
      have hS : Continuous (localSphereCapDistance p.val R):=(innerSL ℝ p.val).continuous.sub continuous_const
      exact (hS.measurable.neg.mul ((localSphereCapCutoffDD_continuous (t j)).measurable.comp hS.measurable)).mul hF
    have he := integral_roundProbability_ambient g hg
    change L*(∫ y:sphere (0:E (n+2)) 1,g y.val ∂sphericalProbability (E (n+2)))=_
    rw [he,←mul_assoc,show L*((roundVolume n).real univ)⁻¹=1 by exact mul_inv_cancel₀ hL.ne',one_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n+1]:Measure (E (n+2)))) (isCompact_unitSphere n).measurableSet] with y hy
    dsimp [g];rw [hEq hy]
  have hEnd := localSphereCapBoundaryMeasure_integral n hn hR hR1 p F hF
  have hEnd' : (∫ y,F y ∂localSphereCapBoundaryMeasure n R p)=∫ y,f y ∂localSphereCapBoundaryMeasure n R p := by
    apply integral_congr_ae
    filter_upwards [localSphereCapBoundaryMeasure_support n R p rfl ⟨by linarith,hτ1.le⟩] with y hy
    exact hEq hy.1
  rw [hEnd'] at hEnd
  rw [hEnd]
  exact (hLim.const_mul L).congr hTransfer

end YauGap.Sampling
