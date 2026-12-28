module

public import YauGap.Sampling.LocalSphereCapBoundaryMeasure
public import YauGap.Sampling.LocalSphereCapCutoffLimits

@[expose] public section
namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Rotation
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

variable {n : ℕ}

/-- Concrete cap cutoff limit: the interior term survives, first
cutoff derivatives vanish, and the second-derivative term converges
to the actual Hausdorff-normalized meridian boundary measure. -/
theorem localSphereCapBoundaryLimit (n : ℕ) (hn : 2≤n)
    {R e : ℝ} (hR : 0<R) (hR1 : R≤1) (p : sphere (0 : E (n+2)) 1) [Nontrivial ((ℝ ∙ (p.val : E (n+2)))ᗮ : Submodule ℝ (E (n+2)))]
    (t : ℕ→ℝ) (ht : ∀j,0<t j) (hte : ∀j,t j≤e) (ht0 : Tendsto t atTop (𝓝 0))
    (G H a b f : E (n+2)→ℝ) (hG : Measurable G) (hGI : Integrable G (sphereVolume n))
    (hH : Continuous H) (ha : ContinuousOn a (unitSphere n))
    (hb : AEStronglyMeasurable b (sphereVolume n))
    (hf : ContinuousOn f (unitSphere n))
    (Cb : ℝ) (hCb : ∀ y∈unitSphere n,‖b y‖≤Cb)
    (hIdentity : ∀ y∈unitSphere n,localSphereCapDistance p.val R y∈Icc 0 e→
      G y=localSphereCapDistance p.val R y*H y) :
    Tendsto (fun j=>∫ y,G y*(localSphereCapCutoff (t j) R p.val y*a y+
      localSphereCapCutoffD (t j) (localSphereCapDistance p.val R y)*b y-
      localSphereCapCutoffDD (t j) (localSphereCapDistance p.val R y)*f y) ∂sphereVolume n) atTop
      (𝓝 ((∫ y in {y|0<localSphereCapDistance p.val R y},G y*a y ∂sphereVolume n)+
        ∫ y,H y*f y ∂localSphereCapBoundaryMeasure n R p)) := by
  let ν:=sphereVolume n
  let : IsFiniteMeasure ν:=finite_sphereVolume n
  have hμ : ∀ᵐ y ∂ν,y∈unitSphere n := ae_restrict_mem (isCompact_unitSphere n).measurableSet
  obtain ⟨Ca,hCa⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn ha
  obtain ⟨Cf,hCf⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hf
  obtain ⟨CH,hCH⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hH.continuousOn
  have hAI := hGI.mul_bdd (local_integrable_continuousOn_sphere _ hμ a ha).1 (hμ.mono hCa)
  have hBI := hGI.mul_bdd hb (hμ.mono hCb)
  have hFI := hGI.mul_bdd (local_integrable_continuousOn_sphere _ hμ f hf).1 (hμ.mono hCf)
  have hLimA:=localSphereCapCutoff_integral_tendsto ν p.val R t ht ht0 (fun y=>G y*a y) hAI
  have hLimB:=localSphereCapCutoffD_error ν p.val R e t ht hte ht0 G H b hG hH.measurable hb hμ CH Cb hCH hCb hIdentity
  have hLimF:=localSphereCapBoundaryMeasure_second_limit n hn hR hR1 p t ht ht0 (fun y=>H y*f y)
    (hH.continuousOn.mul hf)
  have hS : Continuous (localSphereCapDistance p.val R):=(innerSL ℝ p.val).continuous.sub continuous_const
  have hFirst (j : ℕ) : Integrable (fun y=>localSphereCapCutoff (t j) R p.val y*(G y*a y)) ν := by
    have hB : ∀ᵐ y ∂ν,‖localSphereCapCutoff (t j) R p.val y‖≤1 :=
      ae_of_all _ (fun y=>by rw [Real.norm_of_nonneg (localSphereCapCutoff_range (t j) R p.val y).1];exact (localSphereCapCutoff_range (t j) R p.val y).2)
    exact hAI.bdd_mul ((localSphereCapCutoff_contDiff (t j) R p.val).continuous.aestronglyMeasurable) hB
  have hSecond (j : ℕ) :
      Integrable (fun y=>G y*localSphereCapCutoffD (t j) (localSphereCapDistance p.val R y)*b y) ν := by
    have hD:= (localSphereCapCutoffD_continuous (t j)).comp hS
    obtain ⟨D,hD'⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hD.continuousOn
    refine (hBI.mul_bdd hD.aestronglyMeasurable (hμ.mono hD')).congr ?_
    exact ae_of_all _ fun y=>by simp only [Function.comp_apply]; ring
  have hThird (j : ℕ) :
      Integrable (fun y=> -(localSphereCapDistance p.val R y)*
        localSphereCapCutoffDD (t j) (localSphereCapDistance p.val R y)*(H y*f y)) ν := by
    have hD := hS.neg.mul ((localSphereCapCutoffDD_continuous (t j)).comp hS)
    exact local_integrable_continuousOn_sphere _ hμ _ (hD.continuousOn.mul (hH.continuousOn.mul hf))
  have hEqThird (j : ℕ) :
      (fun y=>-(G y*localSphereCapCutoffDD (t j) (localSphereCapDistance p.val R y)*f y))=ᵐ[ν]
      fun y=>-(localSphereCapDistance p.val R y)*localSphereCapCutoffDD (t j) (localSphereCapDistance p.val R y)*(H y*f y) := by
    filter_upwards [hμ] with y hy
    by_cases h:localSphereCapDistance p.val R y∈Icc 0 (t j)
    · rw [hIdentity y hy ⟨h.1,h.2.trans (hte j)⟩];ring
    · rw [localSphereCapCutoffDD_zero (ht j) _ h];ring
  have hEq (j : ℕ) :
      (∫ y,localSphereCapCutoff (t j) R p.val y*(G y*a y) ∂ν)+
      (∫ y,G y*localSphereCapCutoffD (t j) (localSphereCapDistance p.val R y)*b y ∂ν)+
      (∫ y,-localSphereCapDistance p.val R y*localSphereCapCutoffDD (t j) (localSphereCapDistance p.val R y)*(H y*f y) ∂ν)=
      (∫ y,G y*(localSphereCapCutoff (t j) R p.val y*a y+
      localSphereCapCutoffD (t j) (localSphereCapDistance p.val R y)*b y-
      localSphereCapCutoffDD (t j) (localSphereCapDistance p.val R y)*f y) ∂ν) := by
    let f₁:=fun y=>localSphereCapCutoff (t j) R p.val y*(G y*a y)
    let f₂:=fun y=>G y*localSphereCapCutoffD (t j) (localSphereCapDistance p.val R y)*b y
    let f₃:=fun y=>-localSphereCapDistance p.val R y*localSphereCapCutoffDD (t j) (localSphereCapDistance p.val R y)*(H y*f y)
    change (∫ y,f₁ y ∂ν)+(∫ y,f₂ y ∂ν)+(∫ y,f₃ y ∂ν)=_
    have hi₁:Integrable f₁ ν:=hFirst j
    have hi₂:Integrable f₂ ν:=hSecond j
    have hi₃:Integrable f₃ ν:=hThird j
    have h12:Integrable (fun y=>f₁ y+f₂ y) ν:=hi₁.add hi₂
    rw [←integral_add hi₁ hi₂,←integral_add h12 hi₃]
    apply integral_congr_ae
    filter_upwards [hEqThird j] with y hy
    change f₁ y+f₂ y+f₃ y=_
    dsimp [f₁,f₂,f₃]
    rw [←hy]
    ring
  have h := (hLimA.add hLimB).add hLimF
  simpa only [add_zero] using h.congr hEq

end YauGap.Sampling
