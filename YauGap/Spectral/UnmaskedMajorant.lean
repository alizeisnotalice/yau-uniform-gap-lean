module

public import YauGap.Normalization.SelectedComponents
public import YauGap.Normalization.MaskEnergy

@[expose] public noncomputable section

open Filter Function Metric MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Normalization YauGap.Intrinsic

namespace YauGap.Spectral

variable {n:ℕ}

/-- A smooth positive approximation from above of the actual absolute
value. No replacement of the selected signed trace is made. -/
def unmaskedPositiveScalar (ε t:ℝ) : ℝ := Real.sqrt (t^2+ε^2)

theorem unmaskedPositiveScalar_smooth {ε:ℝ} (hε:0<ε) :
    ContDiff ℝ ∞ (unmaskedPositiveScalar ε) :=
  ((contDiff_id.pow 2).add contDiff_const).sqrt (fun t=>by positivity)

theorem unmaskedPositiveScalar_bounds {ε:ℝ} (hε:0<ε) (t:ℝ) :
    0<unmaskedPositiveScalar ε t ∧ |t|≤unmaskedPositiveScalar ε t ∧ unmaskedPositiveScalar ε t≤|t|+ε := by
  unfold unmaskedPositiveScalar
  exact ⟨Real.sqrt_pos.2 (by positivity),
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg ε]),
    (Real.sqrt_le_left (by positivity)).2 (by nlinarith [sq_abs t,mul_nonneg (abs_nonneg t) hε.le])⟩

theorem unmaskedPositiveScalar_deriv {ε:ℝ} (hε:0<ε) (t:ℝ) :
    HasDerivAt (unmaskedPositiveScalar ε) (t/(unmaskedPositiveScalar ε t)) t := by
  have hpos : 0<t^2+ε^2 := by positivity
  have hw := (unmaskedPositiveScalar_bounds hε t).1
  have hinner : HasDerivAt (fun t:ℝ=>t^2+ε^2) (2*t) t := by
    simpa using ((hasDerivAt_id t).pow 2).add_const (ε^2)
  have h := (Real.hasDerivAt_sqrt hpos.ne').comp t hinner
  convert h using 1
  · rfl
  · change t/(unmaskedPositiveScalar ε t)=1/(2*unmaskedPositiveScalar ε t)*(2*t)
    field_simp [hw.ne']

theorem unmaskedPositiveGradient_le (M:Set (E (n+2))) {h:E (n+2)→ℝ}
    (hh:ContDiff ℝ ∞ h) {ε:ℝ} (hε:0<ε) (x:E (n+2)) :
    ‖surfaceGradient M (unmaskedPositiveScalar ε ∘ h) x‖≤‖surfaceGradient M h x‖ := by
  rw [surfaceGradient_scalar_comp (hh.differentiable (by simp) x)
    (unmaskedPositiveScalar_deriv hε (h x)),norm_smul,Real.norm_eq_abs,abs_div,
    abs_of_pos (unmaskedPositiveScalar_bounds hε (h x)).1]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((div_le_one (unmaskedPositiveScalar_bounds hε (h x)).1).2 (unmaskedPositiveScalar_bounds hε (h x)).2.1)

/-- Variance is nonnegative on the actual finite measure, with its
full mass retained, not silently normalized to probability. -/
theorem unmasked_meanConstantMass_le_sq {X:Type*} [MeasurableSpace X]
    (μ:Measure X) [IsFiniteMeasure μ] (hm:0<μ.real univ) {f:X→ℝ}
    (hf:Integrable f μ) (hf₂:Integrable (fun x=>(f x)^2) μ) :
    meanConstantMass μ f ≤ ∫ x,(f x)^2 ∂μ := by
  let c := (∫ x,f x ∂μ)/μ.real univ
  have hN : 0 ≤ ∫ x,(f x-c)^2 ∂μ := integral_nonneg (fun _=>sq_nonneg _)
  have he : (fun x=>(f x-c)^2) =
      ((fun x=>(f x)^2) - (fun x=>(2*c)*f x)) + (fun _=>c^2) := by
    funext x
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  rw [he] at hN
  change 0 ≤ ∫ x, (((fun x=>(f x)^2) - (fun x=>(2*c)*f x)) x + c^2) ∂μ at hN
  rw [integral_add (hf₂.sub (hf.const_mul (2*c))) (integrable_const _)] at hN
  simp only [Pi.sub_apply] at hN
  rw [integral_sub hf₂ (hf.const_mul (2*c)),integral_const_mul,integral_const,smul_eq_mul] at hN
  have heq : (∫ x,(f x)^2 ∂μ)-2*c*(∫x,f x∂μ)+μ.real univ*c^2=
      (∫ x,(f x)^2∂μ)-meanConstantMass μ f := by
    unfold c meanConstantMass
    field_simp [hm.ne']
    <;> ring
  rw [heq] at hN
  exact sub_nonneg.mp hN

theorem unmasked_tail_le_sq {X:Type*} [MeasurableSpace X]
    (μ:Measure X) {v:X→ℝ}
    (hv:Measurable v) (hI:Integrable (fun x=>(v x)^2) μ)
    (hpos:∀x,0≤v x) {c:ℝ} (hc:0<c) :
    (∫ x in {x|c<v x}, (v x)^(3/2:ℝ) ∂μ)≤
      c^(-1/2:ℝ)*(∫x,(v x)^2 ∂μ) := by
  let S := {x|c<v x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hv
  have hp (x:X) (hx:x∈S) : (v x)^(3/2:ℝ)≤c^(-1/2:ℝ)*(v x)^2 := by
    have hx' : c<v x := hx
    have hm := Real.rpow_le_rpow_of_nonpos hc hx'.le (show (-1/2:ℝ)≤0 by norm_num)
    calc
      (v x)^(3/2:ℝ) = (v x)^(-1/2:ℝ)*(v x)^2 := by
        rw [← Real.rpow_natCast,← Real.rpow_add (hc.trans hx')]
        congr 1
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  have hd : Integrable (fun x=>c^(-1/2:ℝ)*(v x)^2) (μ.restrict S) :=
    (hI.const_mul _).integrableOn
  have hI' : Integrable (fun x=>(v x)^(3/2:ℝ)) (μ.restrict S) :=
    hd.mono' (((Real.continuous_rpow_const (q:=(3/2:ℝ)) (by norm_num)).measurable.comp hv).aestronglyMeasurable)
      ((ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hpos x) _)]
        exact hp x hx))
  refine (setIntegral_mono_on hI' hd hS hp).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hI (Eventually.of_forall fun x=>sq_nonneg (v x)))
    (Real.rpow_nonneg hc.le _)

/-- The exact unmasked branch has a fixed amplitude and uniformly positive
bin mass. On those SAME surfaces, SAME selected measures and SAME signed
h, the positive smooth majorants satisfy the printed bounded absolute
defect/constant mass and all truncated tails. The signed defect alone
tends to zero; the absolute defect is only asserted bounded. -/
theorem unmasked_positive_majorant (hn:0<n)
    (M:ℕ→Set (E (n+2))) (hM:∀i,Hypersurface (M i))
    (a q₀:ℝ) (ha:0<a) (hq₀:0<q₀)
    (q:ℕ→ℝ) (hq:∀i,q₀≤q i)
    (h:ℕ→E (n+2)→ℝ) (hh:∀i,ContDiff ℝ ∞ (h i))
    (hMean:∀i,(∫ x,h i x ∂selectedMeasure (areaProbability (M i)) a (q i))=0)
    (hMass:∀i,(∫ x,(h i x)^2 ∂selectedMeasure (areaProbability (M i)) a (q i))=1/q i)
    (hD:Tendsto (fun i=>centeredIntrinsicDefect (M i) (selectedMeasure (areaProbability (M i)) a (q i)) ((n:ℝ)/2) (h i)) atTop (𝓝 0)) :
    let μ i := selectedMeasure (areaProbability (M i)) a (q i)
    let ε (i:ℕ) := (1:ℝ)/((i:ℝ)+1)
    let K i := unmaskedPositiveScalar (ε i) ∘ h i
    (∀i,ContDiff ℝ ∞ (K i)) ∧
    (∀i x,0<K i x ∧ |h i x|≤K i x ∧ K i x≤|h i x|+ε i) ∧
    (∀i x, ‖surfaceGradient (M i) (K i) x‖≤‖surfaceGradient (M i) (h i) x‖) ∧
    Tendsto (fun i=>∫ x,(K i x-|h i x|)^2 ∂μ i) atTop (𝓝 0) ∧
    (∃ C:ℝ,0<C ∧ ∀i,
      (∫ x,(K i x)^2 ∂μ i)≤C ∧
      (∫ x,‖surfaceGradient (M i) (K i) x‖^2 ∂μ i)≤C ∧
      0≤centeredIntrinsicDefect (M i) (μ i) ((n:ℝ)/2) (K i) ∧
      centeredIntrinsicDefect (M i) (μ i) ((n:ℝ)/2) (K i)≤C ∧ meanConstantMass (μ i) (K i)≤C ∧
      ∀c:ℝ,0<c→ (∫ x in {x|c<K i x}, (K i x)^(3/2:ℝ) ∂μ i)≤c^(-1/2:ℝ)*C) := by
  let μ i := selectedMeasure (areaProbability (M i)) a (q i)
  let ε (i:ℕ) := (1:ℝ)/((i:ℝ)+1)
  let K i := unmaskedPositiveScalar (ε i) ∘ h i
  have hqp (i:ℕ) : 0<q i := hq₀.trans_le (hq i)
  have hε (i:ℕ) : 0<ε i := by dsimp [ε]; positivity
  have hε₁ (i:ℕ) : ε i≤1 := by
    dsimp [ε]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [Nat.cast_nonneg (α:=ℝ) i]
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hK (i:ℕ) : ContDiff ℝ ∞ (K i) := (unmaskedPositiveScalar_smooth (hε i)).comp (hh i)
  have hP (i:ℕ) (x:E (n+2)) := unmaskedPositiveScalar_bounds (hε i) (h i x)
  have hG (i:ℕ) (x:E (n+2)) := unmaskedPositiveGradient_le (M i) (hh i) (hε i) x
  let : ∀ i, IsProbabilityMeasure (areaProbability (M i)) := fun i=>Normal.area_probability (hM i)
  let : ∀ i, IsFiniteMeasure (μ i) := fun i=>(areaProbability (M i)).smul_finite ENNReal.ofReal_ne_top
  let D := a^2/q₀
  have hDpos : 0<D := by dsimp [D];positivity
  have hμE (i:ℕ) : (μ i).real univ=a^2/q i := by
    dsimp only [μ,selectedMeasure]
    rw [measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (div_nonneg (sq_nonneg a) (hqp i).le),
      show (areaProbability (M i)).real univ=1 by simp [measureReal_def],mul_one]
  have hμP (i:ℕ) : 0<(μ i).real univ := by rw [hμE]; exact div_pos (sq_pos_of_pos ha) (hqp i)
  have hμ (i:ℕ) : (μ i).real univ≤D := by
    rw [hμE]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hq₀ (hq i)
  have hI (i:ℕ) {f:E (n+2)→ℝ} (hf:Continuous f) : Integrable f (μ i) :=
    ((surface_integrable_of_continuousOn (hM i) hf.continuousOn).smul_measure ENNReal.ofReal_ne_top).smul_measure ENNReal.ofReal_ne_top
  have hIGrad (i:ℕ) {f:E (n+2)→ℝ} (hf:ContDiff ℝ ∞ f) :
      Integrable (fun x=>‖surfaceGradient (M i) f x‖^2) (μ i) :=
    ((integrable_surfaceGradient_sq (hM i) (hf.of_le (by simp))).smul_measure ENNReal.ofReal_ne_top).smul_measure ENNReal.ofReal_ne_top
  have hApprox (i:ℕ) : (∫ x,(K i x-|h i x|)^2 ∂μ i)≤(ε i)^2*D := by
    calc
      _ ≤ ∫ x, ((ε i)^2) ∂μ i := by
        apply integral_mono (hI i (((hK i).continuous.sub (hh i).continuous.abs).pow 2)) (integrable_const _)
        intro x
        exact (sq_le_sq₀ (sub_nonneg.2 (hP i x).2.1) (hε i).le).mpr (sub_le_iff_le_add.mpr (by simpa only [add_comm] using (hP i x).2.2))
      _ = (μ i).real univ * (ε i)^2 := by rw [integral_const,smul_eq_mul]
      _ ≤ _ := by rw [mul_comm ((ε i)^2) D]; exact mul_le_mul_of_nonneg_right (hμ i) (sq_nonneg _)
  have hAppLimit : Tendsto (fun i=>∫ x,(K i x-|h i x|)^2 ∂μ i) atTop (𝓝 0) :=
    squeeze_zero (fun i=>integral_nonneg (fun _=>sq_nonneg _)) hApprox
      (by simpa using (hεlim.pow 2).mul_const D)
  have hKMass (i:ℕ) : (∫ x,(K i x)^2 ∂μ i) = 1/q i+(μ i).real univ*(ε i)^2 := by
    have he : (fun x=>(K i x)^2)=(fun x=>(h i x)^2+(ε i)^2) := by
      funext x
      exact Real.sq_sqrt (by positivity)
    rw [he,integral_add (hI i (f:=fun x=>(h i x)^2) ((hh i).continuous.pow 2)) (integrable_const ((ε i)^2)),
      integral_const,smul_eq_mul,hMass]
  have hKbd (i:ℕ) : (∫ x,(K i x)^2 ∂μ i) ≤ 1/q₀+D := by
    rw [hKMass]
    exact add_le_add (div_le_div_of_nonneg_left zero_le_one hq₀ (hq i))
      (by have h := mul_le_mul (hμ i) ((sq_le_sq₀ (hε i).le zero_le_one).mpr (hε₁ i)) (sq_nonneg _) hDpos.le
          simpa using h)
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hD)
  have hBd (i:ℕ) : centeredIntrinsicDefect (M i) (μ i) ((n:ℝ)/2) (h i)≤B :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hB _ (mem_range_self i))
  have hHB (i:ℕ) : (∫ x,‖surfaceGradient (M i) (h i) x‖^2 ∂μ i) ≤ B+((n:ℝ)/2)*(1/q₀) := by
    have hb := hBd i
    change centeredIntrinsicDefect (M i) (selectedMeasure (areaProbability (M i)) a (q i)) ((n:ℝ)/2) (h i)≤B at hb
    rw [centeredIntrinsicDefect,meanConstantMass,hMean,zero_pow (by norm_num:2≠0),zero_div,sub_zero,hMass] at hb
    have he := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le_one hq₀ (hq i)) (by positivity : 0≤(n:ℝ)/2)
    linarith [hb]
  have hKB (i:ℕ) : (∫ x,‖surfaceGradient (M i) (K i) x‖^2 ∂μ i) ≤ B+((n:ℝ)/2)*(1/q₀) := by
    refine (integral_mono (hIGrad i (hK i)) (hIGrad i (hh i)) (fun x=>?_) ).trans (hHB i)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hG i x)
  have hMeanK (i:ℕ) : meanConstantMass (μ i) (K i)≤∫ x,(K i x)^2 ∂μ i :=
    unmasked_meanConstantMass_le_sq (μ i) (hμP i) (hI i (hK i).continuous) (hI i ((hK i).continuous.pow 2))
  have hDefK (i:ℕ) : centeredIntrinsicDefect (M i) (μ i) ((n:ℝ)/2) (K i)≤B+((n:ℝ)/2)*(1/q₀) := by
    unfold centeredIntrinsicDefect
    exact (sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.2 (hMeanK i)))).trans (hKB i)
  let C := max (1/q₀+D) (B+((n:ℝ)/2)*(1/q₀))+1
  have hmax : max (1/q₀+D) (B+((n:ℝ)/2)*(1/q₀))≤C := le_add_of_nonneg_right zero_le_one
  have hc₁ : 1/q₀+D≤C := (le_max_left _ _).trans hmax
  have hc₂ : B+((n:ℝ)/2)*(1/q₀)≤C := (le_max_right _ _).trans hmax
  have hC : 0<C := (add_pos (div_pos zero_lt_one hq₀) hDpos).trans_le hc₁
  refine ⟨hK,hP,hG,hAppLimit,C,hC,fun i=>⟨(hKbd i).trans hc₁,(hKB i).trans hc₂,
    centeredIntrinsicDefect_selectedMeasure_nonneg (hM i) hn ha (hqp i) (hK i),
    (hDefK i).trans hc₂,(hMeanK i).trans ((hKbd i).trans hc₁),?_⟩⟩
  intro c hc
  exact (unmasked_tail_le_sq (μ i) (hK i).continuous.measurable (hI i ((hK i).continuous.pow 2))
    (fun x=>(hP i x).1.le) hc).trans (mul_le_mul_of_nonneg_left ((hKbd i).trans hc₁) (Real.rpow_nonneg hc.le _))

end YauGap.Spectral
