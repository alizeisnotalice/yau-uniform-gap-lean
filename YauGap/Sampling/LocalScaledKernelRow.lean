module
public import YauGap.Sampling.LocalUniformKernelIteration

@[expose] public section
namespace YauGap.Sampling
open Metric Set Filter MeasureTheory
open scoped ENNReal

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- Dimensionless kernel in the actual physical coordinates; no
unproved dilation of the surface measure is involved. -/
noncomputable def localScaledInversePower (a R : ℝ) (x y : X) : ℝ≥0∞ :=
  ENNReal.ofReal (R^a)*localInversePower a R x y

theorem measurable_localScaledInversePower (a R : ℝ) :
    Measurable (Function.uncurry (localScaledInversePower (X:=X) a R)) :=
  measurable_const.mul (measurable_localInversePower a R)

theorem localScaledInversePower_symm (a R : ℝ) (x y : X) :
    localScaledInversePower a R x y=localScaledInversePower a R y x := by
  unfold localScaledInversePower
  rw [localInversePower_symm a R x y]

/-- Uniform dimensionless dyadic row estimate in the genuine scaled
measure. The bound is chosen before the measure and physical radius. -/
theorem localScaledInversePower_row_uniform (n : ℕ) (a C : ℝ)
    (ha : 0≤a) (han : a<(n:ℝ)) (hC : 0≤C) :
    ∃ B : ℝ≥0∞,B≠⊤∧∀ (η : Measure X) {R : ℝ},0<R→
      (∀ z : X,∀ s : ℝ,0<s→s≤2*R→η (ball z s)≤ENNReal.ofReal (C*(s/R)^n))→
      ∀ z,(∫⁻ y,localScaledInversePower a R z y ∂η)≤B := by
  let b:=(n:ℝ)-a
  let H:=fun j:ℕ=>(C*2^n)*volumeDyadicRadius 1 j ^ b
  have hS : Summable H:=(localInversePower_dyadic_rpow_summable 1 (by norm_num) (sub_pos.mpr han)).mul_left _
  refine ⟨∑' j,ENNReal.ofReal (H j),hS.tsum_ofReal_ne_top,?_⟩
  intro η R hR hGrowth z
  let A:=ENNReal.ofReal (R^a)
  have hMeas (j : ℕ) : Measurable (fun y=>localInversePowerAnnulus a (volumeDyadicRadius R j) z y) :=
    (measurable_localInversePowerAnnulus _ _).comp (measurable_const.prodMk measurable_id)
  have hScaled (s : ℝ) (hs : 0<s) (hss:s≤R) :
      (∫⁻ y,A*localInversePowerAnnulus a s z y ∂η)≤
        ENNReal.ofReal ((C*2^n)*(s/R)^b) := by
    have hG := hGrowth z (2*s) (by positivity) (by linarith)
    have hG' : η (ball z (2*s))≤ENNReal.ofReal ((C/R^n)*(2*s)^n) := by
      convert hG using 2
      rw [div_pow]
      ring
    have hRow := localInversePower_annulus_integral ha hs η n (C/R^n) (by positivity) z hG'
    have hm : Measurable (fun y=>localInversePowerAnnulus a s z y):=
      (measurable_localInversePowerAnnulus _ _).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_const_mul _ hm]
    refine (mul_le_mul_right hRow A).trans_eq ?_
    dsimp [A,b]
    rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),Real.div_rpow hs.le hR.le]
    congr 1
    have hPow : R^a/R^(n:ℝ)=1/R^((n:ℝ)-a) := by rw [←Real.rpow_sub hR,one_div,←Real.rpow_neg hR.le];ring
    rw [←Real.rpow_natCast R n]
    calc
      _=(C*2^n)*(R^a/R^(n:ℝ))*s^((n:ℝ)-a):=by ring
      _=_:=by rw [hPow];ring
  calc
    _≤∫⁻ y,A*(∑' j,localInversePowerAnnulus a (volumeDyadicRadius R j) z y) ∂η :=
      lintegral_mono (fun y=>mul_le_mul_right (localInversePower_le_tsum_annulus a hR z y) A)
    _=∫⁻ y,∑' j,A*localInversePowerAnnulus a (volumeDyadicRadius R j) z y ∂η := by
      simp_rw [ENNReal.tsum_mul_left]
    _=∑' j,∫⁻ y,A*localInversePowerAnnulus a (volumeDyadicRadius R j) z y ∂η := by
      apply lintegral_tsum
      intro j
      exact (measurable_const.mul (hMeas j)).aemeasurable
    _≤_ := by
      apply ENNReal.tsum_le_tsum
      intro j
      have hs := volumeDyadicRadius_pos hR j
      have hsr:=volumeDyadicRadius_le_start hR.le j
      have he : volumeDyadicRadius R j/R=volumeDyadicRadius 1 j := by
        unfold volumeDyadicRadius
        field_simp [hR.ne']
      simpa only [H,he] using hScaled (volumeDyadicRadius R j) hs hsr

theorem localScaledInversePower_rpow {a R r : ℝ} (hR : 0<R) (hr : 0<r) (x y : X) :
    localScaledInversePower a R x y ^ r = localScaledInversePower (a*r) R x y := by
  unfold localScaledInversePower
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le,ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hR.le _) hr.le,
    ←Real.rpow_mul hR.le,localInversePower_rpow hr]

/-- A dimension-only uniform number of nested first-order integrations.
The geometric constants do not retain the physical radius or measure. -/
theorem local_scaled_kernel_uniform_iteration (n : ℕ) (hn : 0<n) (C : ℝ) (hC : 0≤C)
    (A L M₀ : ℝ≥0∞) (hA : A≠⊤) (hL : L≠⊤) (hM : M₀≠⊤) :
    ∃ D : ℝ≥0∞,D≠⊤∧∀ (μ : Measure X) [IsFiniteMeasure μ] (hMass : μ univ≤M₀)
      {R : ℝ},0<R→(∀ x,∀ s:ℝ,0<s→s≤2*R→μ (ball x s)≤ENNReal.ofReal (C*(s/R)^n))→
      ∀ (F : ℕ→X→ℝ≥0∞) (hF : ∀ j,Measurable (F j)),
      (∫⁻ x,F 0 x ∂μ)≤L →
      (∀ j≤n,∀ x,F (j+1) x≤A+localKernelAction μ (localScaledInversePower ((n:ℝ)-1) R) (F j) x) →
      ∀ x,F (n+1) x≤D := by
  let r:=localIterationGain n
  have hn0 : (0:ℝ)<n:=by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n:=by exact_mod_cast hn
  have hr : 0<r := by unfold r localIterationGain;positivity
  have ha : 0≤((n:ℝ)-1)*r:=mul_nonneg (sub_nonneg.mpr hn1) hr.le
  have han : ((n:ℝ)-1)*r<n := by
    dsimp [r,localIterationGain]
    rw [←mul_div_assoc,div_lt_iff₀ hn0]
    nlinarith
  obtain ⟨B,hB,hBound⟩:=localScaledInversePower_row_uniform (X:=X) n _ C ha han hC
  obtain ⟨D,hD,hIter⟩:=local_kernel_finite_source_uniform_iteration (X:=X) n hn B M₀ A L hB hM hA hL
  refine ⟨D,hD,?_⟩
  intro μ _ hMass R hR hGrowth F hF hF0 hRec x
  have hRow (z:X) : (∫⁻ y,localScaledInversePower ((n:ℝ)-1) R z y ^ r ∂μ)≤B := by
    simp_rw [localScaledInversePower_rpow hR hr]
    exact hBound μ hR hGrowth z
  have hCol (z:X) : (∫⁻ y,localScaledInversePower ((n:ℝ)-1) R y z ^ r ∂μ)≤B := by
    simpa only [localScaledInversePower_symm ((n:ℝ)-1) R _ z] using hRow z
  exact hIter μ hMass _ (measurable_localScaledInversePower _ _) hRow hCol F hF hF0 hRec x

theorem local_scaled_kernel_uniform_iteration_coeff (n : ℕ) (hn : 0<n) (C : ℝ) (hC : 0≤C)
    (A L M₀ B₀ : ℝ≥0∞) (hA : A≠⊤) (hL : L≠⊤) (hM : M₀≠⊤) (hB₀ : B₀≠⊤) :
    ∃ D : ℝ≥0∞,D≠⊤∧∀ (μ : Measure X) [IsFiniteMeasure μ] (hMass : μ univ≤M₀)
      {R : ℝ},0<R→(∀ x,∀ s:ℝ,0<s→s≤2*R→μ (ball x s)≤ENNReal.ofReal (C*(s/R)^n))→
      ∀ (F : ℕ→X→ℝ≥0∞) (hF : ∀ j,Measurable (F j)),
      (∫⁻ x,F 0 x ∂μ)≤L →
      (∀ j≤n,∀ x,F (j+1) x≤A+B₀*localKernelAction μ (localScaledInversePower ((n:ℝ)-1) R) (F j) x) →
      ∀ x,F (n+1) x≤D := by
  let r:=localIterationGain n
  have hn0 : (0:ℝ)<n:=by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n:=by exact_mod_cast hn
  have hr : 0<r := by unfold r localIterationGain;positivity
  have ha : 0≤((n:ℝ)-1)*r:=mul_nonneg (sub_nonneg.mpr hn1) hr.le
  have han : ((n:ℝ)-1)*r<n := by
    dsimp [r,localIterationGain]
    rw [←mul_div_assoc,div_lt_iff₀ hn0]
    nlinarith
  obtain ⟨B,hB,hBound⟩:=localScaledInversePower_row_uniform (X:=X) n _ C ha han hC
  let Q:=B₀^r*B
  have hQ : Q≠⊤:=ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr.le hB₀) hB
  obtain ⟨D,hD,hIter⟩:=local_kernel_finite_source_uniform_iteration (X:=X) n hn Q M₀ A L hQ hM hA hL
  refine ⟨D,hD,?_⟩
  intro μ _ hMass R hR hGrowth F hF hF0 hRec x
  have hRow (z:X) : (∫⁻ y,localScaledInversePower ((n:ℝ)-1) R z y ^ r ∂μ)≤B := by
    simp_rw [localScaledInversePower_rpow hR hr]
    exact hBound μ hR hGrowth z
  have hCol (z:X) : (∫⁻ y,localScaledInversePower ((n:ℝ)-1) R y z ^ r ∂μ)≤B := by
    simpa only [localScaledInversePower_symm ((n:ℝ)-1) R _ z] using hRow z
  let G:=localScaledInversePower (X:=X) ((n:ℝ)-1) R
  let K:=fun z y=>B₀*G z y
  have hG:=measurable_localScaledInversePower (X:=X) ((n:ℝ)-1) R
  have hKm : Measurable (Function.uncurry K):=measurable_const.mul hG
  have hRow' (z:X) : (∫⁻ y,K z y^r ∂μ)≤Q := by
    simp_rw [K,ENNReal.mul_rpow_of_nonneg _ _ hr.le]
    have hM : Measurable (fun y=>G z y^r):=local_measurable_rpow (hG.comp (measurable_const.prodMk measurable_id)) _
    rw [lintegral_const_mul _ hM]
    exact mul_le_mul_right (hRow z) _
  have hCol' (z:X) : (∫⁻ y,K y z^r ∂μ)≤Q := by
    simpa only [K,G,localScaledInversePower_symm ((n:ℝ)-1) R _ z] using hRow' z
  have hAct (j:ℕ) (z:X) : localKernelAction μ K (F j) z=B₀*localKernelAction μ G (F j) z := by
    unfold localKernelAction
    have hm : Measurable (fun y=>G z y*F j y):=(hG.comp (measurable_const.prodMk measurable_id)).mul (hF j)
    simp only [K,mul_assoc]
    exact lintegral_const_mul _ hm
  exact hIter μ hMass K hKm hRow' hCol' F hF hF0 (fun j hj z=>by rw [hAct]; exact hRec j hj z) x

end YauGap.Sampling
