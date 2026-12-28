module

public import YauGap.Sampling.ActualSpatialCutoffErrorVolume

@[expose] public noncomputable section
open Filter Function MeasureTheory Finset Set
open scoped ENNReal InnerProductSpace BigOperators
namespace YauGap.Sampling

variable {Y X κ V:Type*} [MeasurableSpace Y] [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

def actualSpatialKernelAction (μ:Measure Y) (χ f:Y→ℝ) (K:Y×X→V) (x:X) : V :=
  ∫ y,(χ y*f y)•K (y,x)∂μ

/-- Fubini for the actual differentiated kernel action, including
integrability of the true vector inner integrals. -/
theorem actualSpatial_profile_volume_error (μ:Measure Y) [IsFiniteMeasure μ]
    (ν:Measure X) [IsFiniteMeasure ν] (J:Finset κ)
    (χ:Y→ℝ) (hχm:Measurable χ) (hχ:∀y,0≤χ y∧χ y≤1)
    (φ:κ→Y→ℝ) (ψ:κ→X→ℝ)
    (hφm:∀m∈J,Measurable (φ m)) (hψm:∀m∈J,Measurable (ψ m))
    (hφ:∀y,∑m∈J,(φ m y)^2≤1) (hψ:∀x,∑m∈J,(ψ m x)^2≤1)
    (g:X→V) (hgm:Measurable g) (K:Y×X→V) (hKm:Measurable K)
    {A C:ℝ} (hA:0≤A) (hC:0≤C) (hg:∀x,‖g x‖≤A)
    (hRow:∀ᵐ y∂μ,(∫⁻ x,ENNReal.ofReal ‖K (y,x)‖∂ν)≤ENNReal.ofReal C) :
    |∑m∈J,∫x,ψ m x*⟪g x,actualSpatialKernelAction μ χ (φ m) K x⟫_ℝ∂ν|≤
      A*C*(∫y,χ y∂μ) := by
  have H:=actualSpatial_profile_volume_error_kernel μ ν J χ hχm hχ φ ψ hφm hψm hφ hψ g hgm K hKm hA hC hg hRow
  have hQ:= (actualSpatial_kernel_mass μ ν χ hχm hχ K hKm hC hRow).1
  let q:=fun z:Y×X=>χ z.1*‖K z‖
  have he (m:κ) (hm:m∈J):
      (∫x,ψ m x*⟪g x,actualSpatialKernelAction μ χ (φ m) K x⟫_ℝ∂ν)=
      ∫y,∫x,χ y*φ m y*ψ m x*⟪g x,K (y,x)⟫_ℝ∂ν∂μ := by
    let Q:=fun z:Y×X=>(χ z.1*φ m z.1)•K z
    have hQm:Measurable Q:=((hχm.comp measurable_fst).mul ((hφm m hm).comp measurable_fst)).smul hKm
    have hf (y:Y):|φ m y|≤1:=by
      have h:=(single_le_sum (f:=fun j=>(φ j y)^2) (fun _ _=>sq_nonneg _) hm).trans (hφ y)
      nlinarith [sq_abs (φ m y),abs_nonneg (φ m y)]
    have hp (x:X):|ψ m x|≤1:=by
      have h:=(single_le_sum (f:=fun j=>(ψ j x)^2) (fun _ _=>sq_nonneg _) hm).trans (hψ x)
      nlinarith [sq_abs (ψ m x),abs_nonneg (ψ m x)]
    have hQI:Integrable Q (μ.prod ν):=by
      refine Integrable.mono' hQ hQm.aestronglyMeasurable (Eventually.of_forall ?_)
      intro z
      dsimp [Q]
      rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hχ z.1).1]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hχ z.1).1 (hf z.1)) (norm_nonneg _)
    let S:=fun z:Y×X=>χ z.1*φ m z.1*ψ m z.2*⟪g z.2,K z⟫_ℝ
    have hS:Measurable S:=(((hχm.comp measurable_fst).mul ((hφm m hm).comp measurable_fst)).mul
      ((hψm m hm).comp measurable_snd)).mul (Measurable.inner (𝕜:=ℝ) (hgm.comp measurable_snd) hKm)
    have hSI:Integrable S (μ.prod ν):=by
      refine Integrable.mono' (hQ.const_mul A) hS.aestronglyMeasurable (Eventually.of_forall ?_)
      intro z
      dsimp [S]
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (hχ z.1).1]
      calc
        _≤χ z.1*|ψ m z.2| * |⟪g z.2,K z⟫_ℝ|:=by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hχ z.1).1 (hf z.1)) (abs_nonneg _)
        _≤χ z.1*|⟪g z.2,K z⟫_ℝ|:=mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (hχ z.1).1 (hp z.2)) (abs_nonneg _)
        _≤χ z.1*(‖g z.2‖*‖K z‖):=mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (hχ z.1).1
        _≤χ z.1*(A*‖K z‖):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hg _) (norm_nonneg _)) (hχ z.1).1
        _=_:=by ring
    have hFiber:∀ᵐ x∂ν,Integrable (fun y=>Q (y,x)) μ:=hQI.prod_left_ae
    have hFubini : (∫x,∫y,S (y,x)∂μ∂ν)=∫y,∫x,S (y,x)∂ν∂μ:=
      (integral_prod_symm S hSI).symm.trans (integral_prod S hSI)
    refine Eq.trans ?_ hFubini
    apply integral_congr_ae
    filter_upwards [hFiber] with x hx
    let L:V→L[ℝ]ℝ:=innerSL ℝ (g x)
    have hComm: (∫y,L (Q (y,x))∂μ)=L (∫y,Q (y,x)∂μ):=L.integral_comp_comm hx
    have hInner: ⟪g x,actualSpatialKernelAction μ χ (φ m) K x⟫_ℝ=
      ∫y,χ y*φ m y*⟪g x,K (y,x)⟫_ℝ∂μ:=by
      change L (∫y,Q (y,x)∂μ)=_
      rw [←hComm]
      apply integral_congr_ae
      filter_upwards with y
      dsimp [L,Q]
      rw [real_inner_smul_right]
    rw [hInner,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    dsimp [S];ring
  have hSum : (∑m∈J,∫x,ψ m x*⟪g x,actualSpatialKernelAction μ χ (φ m) K x⟫_ℝ∂ν)=
      ∑m∈J,∫y,∫x,χ y*φ m y*ψ m x*⟪g x,K (y,x)⟫_ℝ∂ν∂μ:=sum_congr rfl he
  rw [hSum]
  exact H

end YauGap.Sampling
