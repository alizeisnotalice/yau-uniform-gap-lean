module

public import YauGap.Sampling.ActualSpatialCutoffErrorTrace
public import YauGap.Sampling.ActualSpatialCutoffKernelGradient
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Original (6.5): integrate the true differentiated kernel in volume first -/

@[expose] public noncomputable section
open Filter Function MeasureTheory Finset Set
open scoped ENNReal InnerProductSpace BigOperators
namespace YauGap.Sampling

variable {Y X κ V:Type*} [MeasurableSpace Y] [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]

/-- Common actual list factor. The bound is independent of the number
of profiles and does not sum their individual maxima. -/
theorem actualSpatial_profile_correlation_abs (J:Finset κ) (φ ψ:κ→ℝ)
    (hf:∑m∈J,(φ m)^2≤1) (hg:∑m∈J,(ψ m)^2≤1) :
    |∑m∈J,φ m*ψ m|≤1 := by
  calc
    _≤∑m∈J,|φ m*ψ m|:=Finset.abs_sum_le_sum_abs _ _
    _=∑m∈J,|φ m| * |ψ m|:=by simp only [abs_mul]
    _≤Real.sqrt (∑m∈J,|φ m|^2)*Real.sqrt (∑m∈J,|ψ m|^2):=Real.sum_mul_le_sqrt_mul_sqrt J _ _
    _≤1:=by
      simp only [sq_abs]
      have h₁:Real.sqrt (∑m∈J,φ m^2)≤1:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hf
      have h₂:Real.sqrt (∑m∈J,ψ m^2)≤1:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hg
      exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) h₂).trans h₁

/-- Actual positive kernel Tonelli budget, for a finite source and
volume, with uniform full physical row integral. -/
theorem actualSpatial_kernel_mass (μ:Measure Y) [IsFiniteMeasure μ] (ν:Measure X) [IsFiniteMeasure ν]
    (χ:Y→ℝ) (hχm:Measurable χ) (hχ:∀y,0≤χ y∧χ y≤1)
    (K:Y×X→V) (hKm:Measurable K) {C:ℝ} (hC:0≤C)
    (hRow:∀ᵐ y∂μ,(∫⁻ x,ENNReal.ofReal ‖K (y,x)‖∂ν)≤ENNReal.ofReal C) :
    Integrable (fun z:Y×X=>χ z.1*‖K z‖) (μ.prod ν) ∧
    (∫ z,χ z.1*‖K z‖∂μ.prod ν)≤C*∫ y,χ y∂μ := by
  let q:=fun z:Y×X=>χ z.1*‖K z‖
  have hq:Measurable q:=(hχm.comp measurable_fst).mul hKm.norm
  have hχI:Integrable χ μ:=Integrable.of_bound hχm.aestronglyMeasurable 1
    (Eventually.of_forall fun y=>by rw [Real.norm_of_nonneg (hχ y).1];exact (hχ y).2)
  have hE : (∫⁻ z,ENNReal.ofReal (q z)∂μ.prod ν)≤
      ENNReal.ofReal C*∫⁻ y,ENNReal.ofReal (χ y)∂μ := by
    rw [lintegral_prod _ hq.ennreal_ofReal.aemeasurable]
    calc
      _=(∫⁻ y,ENNReal.ofReal (χ y)*(∫⁻ x,ENNReal.ofReal ‖K (y,x)‖∂ν)∂μ):=by
        apply lintegral_congr
        intro y
        change (∫⁻ x,ENNReal.ofReal (χ y*‖K (y,x)‖)∂ν)=_
        rw [show (fun x:X=>ENNReal.ofReal (χ y*‖K (y,x)‖))=
          (fun x=>ENNReal.ofReal (χ y)*ENNReal.ofReal ‖K (y,x)‖)
          from funext (fun x=>ENNReal.ofReal_mul (hχ y).1)]
        have hm : Measurable (fun x:X=>ENNReal.ofReal ‖K (y,x)‖):=(hKm.comp (measurable_const.prodMk measurable_id)).norm.ennreal_ofReal
        rw [lintegral_const_mul _ hm]
      _≤∫⁻ y,ENNReal.ofReal (χ y)*ENNReal.ofReal C∂μ:=lintegral_mono_ae (hRow.mono (fun y hy=>mul_le_mul_right hy _))
      _=_:=by rw [lintegral_mul_const _ hχm.ennreal_ofReal,mul_comm]
  have hFin : (∫⁻ z,ENNReal.ofReal (q z)∂μ.prod ν)≠⊤:=
    (hE.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (by rw [←ofReal_integral_eq_lintegral_ofReal hχI (Eventually.of_forall fun y=>(hχ y).1)];exact ENNReal.ofReal_lt_top))).ne
  have hqI:Integrable q (μ.prod ν):=by
    refine ⟨hq.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have he : (fun z:Y×X=>ENNReal.ofReal ‖q z‖)=(fun z=>ENNReal.ofReal (q z)):=by
      funext z
      rw [Real.norm_of_nonneg (mul_nonneg (hχ z.1).1 (norm_nonneg _))]
    change (∫⁻ z,ENNReal.ofReal ‖q z‖∂μ.prod ν)<⊤
    rw [he]
    exact hFin.lt_top
  refine ⟨hqI,?_⟩
  have hN:∀z:Y×X,0≤q z:=fun z=>mul_nonneg (hχ z.1).1 (norm_nonneg _)
  rw [←ofReal_integral_eq_lintegral_ofReal hqI (Eventually.of_forall hN),
    ←ofReal_integral_eq_lintegral_ofReal hχI (Eventually.of_forall fun y=>(hχ y).1),
    ←ENNReal.ofReal_mul hC] at hE
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (integral_nonneg fun y=>(hχ y).1))).mp hE

/-- Integrated volume cutoff error for the actual kernel double
integral. It supplies the uniform leading Cb estimate once t=b*r
and the cutoff derivative bound is C'/r. -/
theorem actualSpatial_profile_volume_error_kernel (μ:Measure Y) [IsFiniteMeasure μ]
    (ν:Measure X) [IsFiniteMeasure ν] (J:Finset κ)
    (χ:Y→ℝ) (hχm:Measurable χ) (hχ:∀y,0≤χ y∧χ y≤1)
    (φ:κ→Y→ℝ) (ψ:κ→X→ℝ)
    (hφm:∀m∈J,Measurable (φ m)) (hψm:∀m∈J,Measurable (ψ m))
    (hφ:∀y,∑m∈J,(φ m y)^2≤1) (hψ:∀x,∑m∈J,(ψ m x)^2≤1)
    (g:X→V) (hgm:Measurable g) (K:Y×X→V) (hKm:Measurable K)
    {A C:ℝ} (hA:0≤A) (hC:0≤C) (hg:∀x,‖g x‖≤A)
    (hRow:∀ᵐ y∂μ,(∫⁻ x,ENNReal.ofReal ‖K (y,x)‖∂ν)≤ENNReal.ofReal C) :
    |∑m∈J,∫ y,∫ x,χ y*φ m y*ψ m x*⟪g x,K (y,x)⟫_ℝ∂ν∂μ|≤
      A*C*(∫ y,χ y∂μ) := by
  let q:=fun z:Y×X=>χ z.1*‖K z‖
  let P:=fun m (z:Y×X)=>χ z.1*φ m z.1*ψ m z.2*⟪g z.2,K z⟫_ℝ
  have H:=actualSpatial_kernel_mass μ ν χ hχm hχ K hKm hC hRow
  have hQint:Integrable q (μ.prod ν):=H.1
  have hQint':Integrable (fun z=>A*q z) (μ.prod ν):=hQint.const_mul A
  have hP_m (m:κ) (hm:m∈J):Measurable (P m):=
    (((hχm.comp measurable_fst).mul ((hφm m hm).comp measurable_fst)).mul
      ((hψm m hm).comp measurable_snd)).mul
        (Measurable.inner (𝕜:=ℝ) (hgm.comp measurable_snd) hKm)
  have hϕ (m:κ) (hm:m∈J) (y:Y):|φ m y|≤1:=by
    have h:=(single_le_sum (f:=fun j=>(φ j y)^2) (fun _ _=>sq_nonneg _) hm).trans (hφ y)
    nlinarith [sq_abs (φ m y),abs_nonneg (φ m y)]
  have hψ₀ (m:κ) (hm:m∈J) (x:X):|ψ m x|≤1:=by
    have h:=(single_le_sum (f:=fun j=>(ψ j x)^2) (fun _ _=>sq_nonneg _) hm).trans (hψ x)
    nlinarith [sq_abs (ψ m x),abs_nonneg (ψ m x)]
  have hPI (m:κ) (hm:m∈J):Integrable (P m) (μ.prod ν):=by
    refine Integrable.mono' hQint' (hP_m m hm).aestronglyMeasurable (Eventually.of_forall ?_)
    intro z
    dsimp [P,q]
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (hχ z.1).1]
    calc
      _≤χ z.1*|ψ m z.2| * |⟪g z.2,K z⟫_ℝ|:=by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact mul_le_of_le_one_right (hχ z.1).1 (hϕ m hm z.1)
      _≤χ z.1*|⟪g z.2,K z⟫_ℝ|:=mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (hχ z.1).1 (hψ₀ m hm z.2)) (abs_nonneg _)
      _≤χ z.1*(‖g z.2‖*‖K z‖):=mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (hχ z.1).1
      _≤χ z.1*(A*‖K z‖):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hg _) (norm_nonneg _)) (hχ z.1).1
      _=_:=by ring
  let T:=fun z=>∑m∈J,P m z
  have hTI:Integrable T (μ.prod ν):=integrable_finsetSum J hPI
  have hPoint (z:Y×X):|T z|≤A*q z:=by
    have he:T z=χ z.1*⟪g z.2,K z⟫_ℝ*(∑m∈J,φ m z.1*ψ m z.2):=by
      unfold T P
      rw [mul_sum]
      apply sum_congr rfl
      intro m _;ring
    rw [he,abs_mul,abs_mul,abs_of_nonneg (hχ z.1).1]
    calc
      _≤χ z.1*|⟪g z.2,K z⟫_ℝ|:=mul_le_of_le_one_right (mul_nonneg (hχ z.1).1 (abs_nonneg _))
        (actualSpatial_profile_correlation_abs J (fun m=>φ m z.1) (fun m=>ψ m z.2) (hφ _) (hψ _))
      _≤χ z.1*(‖g z.2‖*‖K z‖):=mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (hχ z.1).1
      _≤χ z.1*(A*‖K z‖):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hg _) (norm_nonneg _)) (hχ z.1).1
      _=_:=by dsimp [q];ring
  have he : (∑m∈J,∫ y,∫ x,χ y*φ m y*ψ m x*⟪g x,K (y,x)⟫_ℝ∂ν∂μ)=∫z,T z∂μ.prod ν:=by
    rw [show (∫z,T z∂μ.prod ν)=∑m∈J,∫ z,P m z∂μ.prod ν from integral_finsetSum J hPI]
    apply sum_congr rfl
    intro m hm
    exact (integral_prod (P m) (hPI m hm)).symm
  rw [he]
  refine (abs_integral_le_integral_abs (f:=T)).trans ((integral_mono hTI.abs hQint' hPoint).trans ?_)
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left H.2 hA).trans_eq ?_
  ring

end YauGap.Sampling
