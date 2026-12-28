module

public import YauGap.Spectral.NormalChainSphereVolume
public import YauGap.Spectral.NormalChainDensity
public import YauGap.Spectral.NormalChainMeasureCompactness

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

variable {X : Type*} [MeasurableSpace X]

theorem normal_chain_integrable_posPart (μ : Measure X) (f : X→ℝ) (hf : Integrable f μ) :
    Integrable (fun y=>max (f y) 0) μ := by
  refine hf.norm.mono' ((continuous_id.max continuous_const).comp_aestronglyMeasurable hf.aestronglyMeasurable) ?_
  exact ae_of_all _ fun y=>by
    change ‖max (f y) 0‖≤‖f y‖
    rw [Real.norm_of_nonneg (le_max_right _ _),Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)

/-- A literal signed density, using its two positive integrable parts. -/
noncomputable def normalChainSignedDensity (μ : Measure X) (f : X→ℝ) (hf : Integrable f μ) : SignedMeasure X := by
  let : IsFiniteMeasure (normalChainDensity μ (fun y=>max (f y) 0)) :=
    normal_chain_density_finite _ _ (normal_chain_integrable_posPart μ f hf) (ae_of_all _ fun _=>le_max_right _ _)
  let : IsFiniteMeasure (normalChainDensity μ (fun y=>max (-f y) 0)) :=
    normal_chain_density_finite _ _ (normal_chain_integrable_posPart μ (fun y=>-f y) hf.neg) (ae_of_all _ fun _=>le_max_right _ _)
  exact (normalChainDensity μ fun y=>max (f y) 0).toSignedMeasure -
    (normalChainDensity μ fun y=>max (-f y) 0).toSignedMeasure

theorem normal_chain_signed_density_variation (μ : Measure X) (f : X→ℝ) (hf : Integrable f μ) :
    (normalChainSignedDensity μ f hf).variation≤normalChainDensity μ (fun y=>|f y|) := by
  unfold normalChainSignedDensity
  refine VectorMeasure.variation_sub_le.trans ?_
  simp only [Measure.variation_toSignedMeasure]
  unfold normalChainDensity
  rw [← withDensity_add_left₀ ((normal_chain_integrable_posPart μ f hf).aemeasurable.ennreal_ofReal)]
  apply withDensity_mono
  exact ae_of_all _ fun y=>by
    change ENNReal.ofReal (max (f y) 0)+ENNReal.ofReal (max (-f y) 0)≤ENNReal.ofReal |f y|
    apply le_of_eq
    rw [← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
    congr 1
    rcases le_total (f y) 0 with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h,zero_add]
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h,add_zero]

theorem normal_chain_signed_density_integral (μ : Measure X) (f : X→ℝ) (hf : Integrable f μ)
    (φ:X→ℝ) (hφ:Measurable φ) (C:ℝ) (hB:∀x,|φ x|≤C) :
    (∫ᵛ y,φ y ∂•normalChainSignedDensity μ f hf)=∫ y,φ y*f y ∂μ := by
  let p := normalChainDensity μ (fun y=>max (f y) 0)
  let q := normalChainDensity μ (fun y=>max (-f y) 0)
  let : IsFiniteMeasure p := normal_chain_density_finite _ _ (normal_chain_integrable_posPart μ f hf) (ae_of_all _ fun _=>le_max_right _ _)
  let : IsFiniteMeasure q := normal_chain_density_finite _ _ (normal_chain_integrable_posPart μ (fun y=>-f y) hf.neg) (ae_of_all _ fun _=>le_max_right _ _)
  let B := ContinuousLinearMap.lsmul ℝ ℝ (E:=ℝ)
  have hFlip : B.flip=B := by ext;simp [B,smul_eq_mul]
  have hI (ν:Measure X) [IsFiniteMeasure ν] : ν.toSignedMeasure.Integrable φ := by
    change Integrable φ ν.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact (integrable_const C).mono' hφ.aestronglyMeasurable (ae_of_all _ fun x=>by simpa only [Real.norm_eq_abs] using hB x)
  change (∫ᵛ y,φ y ∂[B;p.toSignedMeasure-q.toSignedMeasure])=_
  rw [← hFlip,VectorMeasure.integral_sub_vectorMeasure (hI p) (hI q)]
  simp only [B,VectorMeasure.integral_toSignedMeasure]
  rw [normal_chain_density_integral _ _ _ (normal_chain_integrable_posPart μ f hf).aemeasurable (ae_of_all _ fun _=>le_max_right _ _),
    normal_chain_density_integral _ _ _ (normal_chain_integrable_posPart μ (fun y=>-f y) hf.neg).aemeasurable (ae_of_all _ fun _=>le_max_right _ _)]
  have hMul (g:X→ℝ) (hg:Integrable g μ) : Integrable (fun y=>g y*φ y) μ := by
    apply (hg.norm.const_mul C).mono' (hg.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
    exact ae_of_all _ fun y=>by
      change ‖g y*φ y‖≤C*‖g y‖
      rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs,mul_comm C]
      exact mul_le_mul_of_nonneg_left (hB y) (abs_nonneg _)
  rw [← integral_sub (hMul _ (normal_chain_integrable_posPart μ f hf)) (hMul _ (normal_chain_integrable_posPart μ (fun y=>-f y) hf.neg))]
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by
    change max (f y) 0*φ y-max (-f y) 0*φ y=φ y*f y
    rcases le_total 0 (f y) with h|h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)];ring
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)];ring

theorem normal_chain_density_add (μ : Measure X) (f g : X→ℝ)
    (hf : AEMeasurable f μ) (h₀ : ∀ y,0≤f y) (h₁ : ∀ y,0≤g y) :
    normalChainDensity μ (fun y=>f y+g y)=normalChainDensity μ f+normalChainDensity μ g := by
  unfold normalChainDensity
  rw [← withDensity_add_left₀ hf.ennreal_ofReal _]
  congr 1
  funext y
  exact ENNReal.ofReal_add (h₀ y) (h₁ y)

theorem normal_chain_signed_mixed_variation {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (μ : Measure X) (f g : X→E') (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfg : Integrable (fun y=>⟪f y,g y⟫_ℝ) μ) :
    (normalChainSignedDensity μ (fun y=>⟪f y,g y⟫_ℝ) hfg).variation ≤
      normalChainDensity μ (fun y=>‖f y‖^2)+normalChainDensity μ (fun y=>‖g y‖^2) := by
  refine (normal_chain_signed_density_variation μ _ hfg).trans ?_
  rw [← normal_chain_density_add μ _ _ hf.norm.integrable_sq.aemeasurable (fun _=>sq_nonneg _) (fun _=>sq_nonneg _)]
  apply withDensity_mono
  exact ae_of_all _ fun y=>by
    apply ENNReal.ofReal_le_ofReal
    change |⟪f y,g y⟫_ℝ|≤‖f y‖^2+‖g y‖^2
    exact (abs_real_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖f y‖-‖g y‖),sq_nonneg ‖f y‖,sq_nonneg ‖g y‖])

end YauGap.Spectral
