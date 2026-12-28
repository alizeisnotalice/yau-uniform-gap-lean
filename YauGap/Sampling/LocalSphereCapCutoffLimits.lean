module

public import YauGap.Sampling.LocalSphereCapCollarIdentity
public import YauGap.Sampling.LocalConformalPotentialLimit

@[expose] public section
namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge YauGap.Harmonic
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

variable {n : ℕ}

theorem localSphereCapCutoff_integral_tendsto (μ : Measure (E (n+2)))
    (p : E (n+2)) (R : ℝ) (t : ℕ→ℝ) (ht : ∀j,0<t j) (ht0 : Tendsto t atTop (𝓝 0))
    (f : E (n+2)→ℝ) (hf : Integrable f μ) :
    Tendsto (fun j=>∫ y,localSphereCapCutoff (t j) R p y*f y ∂μ) atTop
      (𝓝 (∫ y in {y|0<localSphereCapDistance p R y},f y ∂μ)) := by
  have hOpen : IsOpen {y|0<localSphereCapDistance p R y} :=
    isOpen_lt continuous_const ((innerSL ℝ p).continuous.sub continuous_const)
  rw [←integral_indicator hOpen.measurableSet]
  refine tendsto_integral_of_dominated_convergence (fun y=>‖f y‖)
    (fun j=>((localSphereCapCutoff_contDiff (t j) R p).continuous.aestronglyMeasurable).mul hf.1)
    hf.norm ?_ ?_
  · intro j
    exact ae_of_all _ fun y=>by
      rw [norm_mul,Real.norm_of_nonneg (localSphereCapCutoff_range (t j) R p y).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (localSphereCapCutoff_range (t j) R p y).2
  · exact ae_of_all _ fun y=>by
      by_cases hs : 0<localSphereCapDistance p R y
      · rw [indicator_of_mem hs]
        have he : (fun j=>localSphereCapCutoff (t j) R p y*f y)=ᶠ[atTop] fun _=>f y := by
          filter_upwards [ht0.eventually (eventually_lt_nhds hs)] with j hj
          rw [localSphereCapCutoff_one (ht j) R p y hj.le,one_mul]
        exact tendsto_const_nhds.congr' he.symm
      · rw [indicator_of_notMem hs]
        have he : (fun j=>localSphereCapCutoff (t j) R p y*f y)=fun _=>0 := by
          funext j;rw [localSphereCapCutoff_zero (ht j) R p y (le_of_not_gt hs),zero_mul]
        rw [he]
        exact tendsto_const_nhds

/-- Cutoff first-derivative errors vanish: G=s H on the actual
collar, sχ′ is uniformly bounded and tends pointwise to zero,
and no gradient of the singular kernel is differentiated. -/
theorem localSphereCapCutoffD_error (μ : Measure (E (n+2))) [IsFiniteMeasure μ]
    (p : E (n+2)) (R ε : ℝ) (t : ℕ→ℝ) (ht : ∀j,0<t j) (htε : ∀j,t j≤ε)
    (ht0 : Tendsto t atTop (𝓝 0)) (G H f : E (n+2)→ℝ)
    (hG : Measurable G) (hH : Measurable H) (hf : AEStronglyMeasurable f μ)
    (hμ : ∀ᵐ y ∂μ,y∈unitSphere n)
    (C₁ C₂ : ℝ) (hHBound : ∀ y∈unitSphere n,‖H y‖≤C₁)
    (hfBound : ∀ y∈unitSphere n,‖f y‖≤C₂)
    (hIdentity : ∀ y∈unitSphere n,localSphereCapDistance p R y∈Icc 0 ε→G y=localSphereCapDistance p R y*H y) :
    Tendsto (fun j=>∫ y,G y*localSphereCapCutoffD (t j) (localSphereCapDistance p R y)*f y ∂μ)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hCut⟩:=localSphereCapCutoffD_uniform_product
  have hS : Continuous (localSphereCapDistance p R) := (innerSL ℝ p).continuous.sub continuous_const
  have hEq (j : ℕ) : (fun y=>G y*localSphereCapCutoffD (t j) (localSphereCapDistance p R y)*f y)=ᵐ[μ]
      fun y=>(localSphereCapDistance p R y*localSphereCapCutoffD (t j) (localSphereCapDistance p R y))*(H y*f y) := by
    filter_upwards [hμ] with y hy
    by_cases h : localSphereCapDistance p R y∈Icc 0 (t j)
    · rw [hIdentity y hy ⟨h.1,h.2.trans (htε j)⟩];ring
    · rw [localSphereCapCutoffD_zero (ht j) _ h];simp
  have hLim : Tendsto (fun j=>∫ y,(localSphereCapDistance p R y*localSphereCapCutoffD (t j)
      (localSphereCapDistance p R y))*(H y*f y) ∂μ) atTop (𝓝 (∫ y,(0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _=>C*max C₁ 0*max C₂ 0)
      (fun j=>((hS.mul ((localSphereCapCutoffD_continuous (t j)).comp hS)).aestronglyMeasurable).mul
        (hH.aestronglyMeasurable.mul hf)) (integrable_const _) ?_ ?_
    · intro j
      filter_upwards [hμ] with y hy
      change ‖(localSphereCapDistance p R y*localSphereCapCutoffD (t j)
        (localSphereCapDistance p R y))*(H y*f y)‖≤C*max C₁ 0*max C₂ 0
      rw [norm_mul, norm_mul (H y) (f y),Real.norm_eq_abs]
      change |localSphereCapDistance p R y*localSphereCapCutoffD (t j) (localSphereCapDistance p R y)| *
        (‖H y‖*‖f y‖)≤C*max C₁ 0*max C₂ 0
      have hHF : ‖H y‖*‖f y‖≤max C₁ 0 * max C₂ 0 :=
        mul_le_mul ((hHBound y hy).trans (le_max_left _ _)) ((hfBound y hy).trans (le_max_left _ _))
          (norm_nonneg _) (le_max_right _ _)
      have h : |localSphereCapDistance p R y*localSphereCapCutoffD (t j) (localSphereCapDistance p R y)| *
        (‖H y‖*‖f y‖)≤C*(max C₁ 0*max C₂ 0) :=
        mul_le_mul (hCut (ht j) _) hHF (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hC.le
      exact h.trans_eq (by ring)
    · exact ae_of_all _ fun y=>by
        by_cases hz:localSphereCapDistance p R y≤0
        · by_cases he:localSphereCapDistance p R y=0
          · simp [he]
          · have h : ∀j,localSphereCapDistance p R y∉Icc 0 (t j) :=
              fun j h=>he (le_antisymm hz h.1)
            simp_rw [localSphereCapCutoffD_zero (ht _) _ (h _),mul_zero,zero_mul]
            exact tendsto_const_nhds
        · have hPos : 0<localSphereCapDistance p R y:=lt_of_not_ge hz
          have he : (fun j=>(localSphereCapDistance p R y*localSphereCapCutoffD (t j)
              (localSphereCapDistance p R y))*(H y*f y))=ᶠ[atTop] fun _=>0 := by
            filter_upwards [ht0.eventually (eventually_lt_nhds hPos)] with j hj
            rw [localSphereCapCutoffD_zero (ht j) _ (fun h=>hj.not_ge h.2)];simp
          exact tendsto_const_nhds.congr' he.symm
  rw [integral_zero] at hLim
  exact hLim.congr (fun j=>(integral_congr_ae (hEq j)).symm)

end YauGap.Sampling
