module

public import YauGap.Spectral.NormalChainCampanato
public import Mathlib.MeasureTheory.Integral.Average

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal MeasureTheory Topology

namespace YauGap.Spectral

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- Terminal local Poincare growth gives the actual bounded continuous
representative. All balls are open in the estimates, and the
differentiation step uses the true closed-ball theorem with a
uniform volume comparison, so sphere-level atoms need not be assumed absent. -/
theorem normal_chain_campanato_continuous (μ : Measure X) [IsFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] (f : X→ℝ) (hf : MemLp f 2 μ) (n : ℕ)
    (c U D : ℝ) (hc : 0<c) (hU : 0≤U) (hD : 0≤D)
    (hVol : ∀ x r,0 < r → r ≤ 1/2 → c*r^(n+1)≤μ.real (ball x r) ∧ μ.real (ball x r)≤U*r^(n+1))
    (hOsc : ∀ x r,0 < r → r ≤ 1/8 → Poincare.errorSq μ (ball x r) f (normalChainMean μ f x r)≤D*r^(n+2)) :
    ∃ W : X→ℝ,Continuous W ∧ (W=ᵐ[μ] f) ∧ ∃ C:ℝ,∀ x,|W x|≤C := by
  let R : ℝ := 1/32
  let s (j : ℕ) := R*(1/2:ℝ)^j
  let A (x : X) (j : ℕ) := normalChainMean μ f x (s j)
  let t := Real.sqrt (1/2)
  let K := Real.sqrt (D*(2:ℝ)^(n+1)/c)*Real.sqrt R
  have hK : 0≤K := by positivity
  have ht : t<1 := by
    dsimp [t]
    exact (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).mpr (by norm_num)
  have ht₀ : 0≤t := Real.sqrt_nonneg _
  have hs (j:ℕ) : 0<s j := mul_pos (by norm_num [R]) (pow_pos (by norm_num) _)
  have hsR (j:ℕ) : s j≤R := by
    dsimp [s]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num [R])).trans_eq (mul_one _)
  have hsR' (j:ℕ) : s j≤1/32 := hsR j
  have hHalf (j:ℕ) : s (j+1)=s j/2 := by simp only [s,pow_succ];ring
  have hRoot (j:ℕ) : Real.sqrt (s j)=Real.sqrt R*t^j := by
    change Real.sqrt (R*(1/2:ℝ)^j)=Real.sqrt R*t^j
    rw [Real.sqrt_mul (by norm_num [R])]
    congr 1
    change Real.sqrt ((1/2:ℝ)^j)=(Real.sqrt (1/2:ℝ))^j
    simp only [Real.sqrt_eq_rpow]
    exact (Real.rpow_pow_comm (by norm_num : 0≤(1/2:ℝ)) _ _).symm
  have hStep (x : X) (j:ℕ) : dist (A x j) (A x (j+1))≤K*t^j := by
    have hvol := (hVol x (s j/2) (div_pos (hs j) (by norm_num)) (by linarith only [hsR' j])).1
    have h := normal_chain_mean_half_increment μ f hf n n x (hs j) hc hD hvol (hOsc x (s j) (hs j) (by linarith only [hsR' j]))
    change dist (normalChainMean μ f x (s j)) (normalChainMean μ f x (s (j+1)))≤_
    rw [hHalf]
    have he : ((n:ℝ)+1-(n:ℝ))/2=1/2 := by ring
    rw [he,← Real.sqrt_eq_rpow,hRoot] at h
    exact h.trans_eq (by dsimp only [K];ring)
  have hEx (x:X) : ∃ w,Tendsto (A x) atTop (𝓝 w) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric t K ht (hStep x))
  choose W hW using hEx
  have hTail (x:X) (j:ℕ) : dist (A x j) (W x)≤K*t^j/(1-t) :=
    dist_le_of_le_geometric_of_tendsto t K ht (hStep x) (hW x) j
  let L := 2*Real.sqrt (D*(4:ℝ)^(n+2)/c)*Real.sqrt R
  have hCompare (x y:X) (j:ℕ) (hxy:dist x y≤s j) : dist (A x j) (A y j)≤L*t^j := by
    have hvol (z:X) := (hVol z (s j) (hs j) (by linarith only [hsR' j])).1
    have hMean (z:X) := normal_chain_mean_eq μ f z (s j) ((mul_pos hc (pow_pos (hs j) _)).trans_le (hvol z))
    have hE := normal_chain_nearby_ball_mean_comparison μ f hf n x y (hs j) hxy
      (normalChainMean μ f x (4*s j)) (A x j) (A y j) c D hc hD hvol
      (hMean x) (hMean y) (hOsc x (4*s j) (mul_pos (by norm_num) (hs j)) (by linarith only [hsR' j]))
    rw [Real.dist_eq]
    rw [hRoot] at hE
    exact hE.trans_eq (by dsimp only [L];ring)
  have hNear (x y:X) (j:ℕ) (hxy:dist x y≤s j) :
      dist (W x) (W y)≤(2*K/(1-t)+L)*t^j := by
    have h₁ := dist_triangle (W x) (A x j) (W y)
    have h₂ := dist_triangle (A x j) (A y j) (W y)
    have h₃ := hTail x j
    rw [dist_comm (A x j)] at h₃
    have h₄ := hTail y j
    have h₅ := hCompare x y j hxy
    have he : K*t^j/(1-t)+(L*t^j+K*t^j/(1-t))=(2*K/(1-t)+L)*t^j := by
      field_simp [sub_ne_zero.mpr ht.ne'];ring
    exact (h₁.trans (add_le_add h₃ (h₂.trans (add_le_add h₅ h₄)))).trans_eq he
  have hWC : Continuous W := by
    refine Metric.continuous_iff.mpr ?_
    intro x ε hε
    have h : Tendsto (fun j:ℕ=>(2*K/(1-t)+L)*t^j) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x:=2*K/(1-t)+L)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one ht₀ ht)
    obtain ⟨j,hj⟩ := (h.eventually (gt_mem_nhds hε)).exists
    exact ⟨s j,hs j,fun y hy=>(hNear y x j hy.le).trans_lt hj⟩
  have hA₀ (x:X) : |A x 0|≤Real.sqrt ((∫ y,(f y)^2 ∂μ)/(c*R^(n+1))) := by
    have hVolR : c*R^(n+1)≤μ.real (ball x R) := (hVol x R (by norm_num [R]) (by norm_num [R])).1
    have hpos : 0<μ.real (ball x R) := (mul_pos hc (pow_pos (by norm_num [R]) _)).trans_le hVolR
    have hMean := normal_chain_mean_difference (μ.restrict (ball x R)) f 0 (normalChainMean μ f x R)
      (hf.mono_measure Measure.restrict_le_self) (by simpa only [measureReal_restrict_apply_univ] using hpos)
      (by rw [measureReal_restrict_apply_univ];exact normal_chain_mean_eq μ f x R hpos)
    change |normalChainMean μ f x (R*(1/2:ℝ)^0)|≤_
    rw [pow_zero,mul_one]
    simp only [sub_zero,measureReal_restrict_apply_univ] at hMean
    refine hMean.trans (Real.sqrt_le_sqrt (div_le_div₀ (integral_nonneg (fun _=>sq_nonneg _))
      (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _=>sq_nonneg _) hf.integrable_sq)
      (mul_pos hc (pow_pos (by norm_num [R]) _)) hVolR))
  refine ⟨W,hWC,?_,⟨K/(1-t)+Real.sqrt ((∫ y,(f y)^2 ∂μ)/(c*R^(n+1))),?_⟩⟩
  · have hlim := normal_chain_dyadic_radii_tendsto (R:=R) (by norm_num [R])
    have hloc := (hf.integrable (by norm_num)).locallyIntegrable
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub μ hloc 1] with x hx
    have hC : ∀ᶠ j in atTop,x∈closedBall x (1*s j) :=
      Eventually.of_forall fun j=>by simpa only [one_mul,mem_closedBall,dist_self] using (hs j).le
    have hDx := hx (fun _ : ℕ=>x) s hlim hC
    have hErr (j:ℕ) : dist (A x j) (f x)≤
        (U*(2:ℝ)^(n+1)/c)*(⨍ y in closedBall x (s j),‖f y-f x‖ ∂μ) := by
      let r := s j
      let ν := μ.restrict (ball x r)
      let ξ := μ.restrict (closedBall x r)
      have hr := hs j
      have hrR : r≤1/32 := hsR' j
      have hvol := (hVol x r hr (by linarith only [hrR])).1
      have hν : 0<ν.real univ := by rw [measureReal_restrict_apply_univ];exact (mul_pos hc (pow_pos hr _)).trans_le hvol
      have hξ : 0<ξ.real univ := by
        rw [measureReal_restrict_apply_univ] at hν ⊢
        exact hν.trans_le (measureReal_mono ball_subset_closedBall)
      have hξV : ξ.real univ≤U*(2*r)^(n+1) := by
        rw [measureReal_restrict_apply_univ]
        refine (measureReal_mono (closedBall_subset_ball (show r<2*r by linarith))).trans
          (hVol x (2*r) (by positivity) (by linarith only [hrR])).2
      have hR : ξ.real univ/ν.real univ≤U*(2:ℝ)^(n+1)/c := by
        calc
          _ ≤ U*(2*r)^(n+1)/(c*r^(n+1)) :=
            div_le_div₀ (by positivity) hξV (by positivity) (by rw [measureReal_restrict_apply_univ];exact hvol)
          _ = _ := by rw [mul_pow];field_simp [hc.ne',pow_ne_zero _ (show r≠0 from hr.ne')]
      have hInt : Integrable (fun y=>f y-f x) μ := (hf.integrable (by norm_num)).sub (integrable_const _)
      have hEq : normalChainMean μ f x r-f x=(∫ y,f y-f x ∂ν)/ν.real univ := by
        rw [normalChainMean,Poincare.center,integral_sub ((hf.integrable (by norm_num)).restrict) (integrable_const _),
          integral_const,smul_eq_mul,show ν.real univ=μ.real (ball x r) from measureReal_restrict_apply_univ _]
        have hμ : 0<μ.real (ball x r) := by rw [measureReal_restrict_apply_univ] at hν;exact hν
        field_simp [hμ.ne']
      change |normalChainMean μ f x r-f x|≤_
      rw [hEq,abs_div,abs_of_pos hν,average_eq,smul_eq_mul]
      have hNorm := norm_integral_le_integral_norm (μ:=ν) (fun y=>f y-f x)
      have hI : (∫ y,‖f y-f x‖ ∂ν)≤ ∫ y,‖f y-f x‖ ∂ξ :=
        integral_mono_measure (Measure.restrict_mono_set μ ball_subset_closedBall) (ae_of_all _ fun _=>norm_nonneg _) hInt.norm.restrict
      calc
        _ ≤ (∫ y,‖f y-f x‖ ∂ξ)/ν.real univ :=
          div_le_div_of_nonneg_right ((show |∫ y,f y-f x ∂ν|≤∫ y,‖f y-f x‖ ∂ν by simpa only [Real.norm_eq_abs] using hNorm).trans hI) hν.le
        _ = (ξ.real univ/ν.real univ)*( (ξ.real univ)⁻¹*∫ y,‖f y-f x‖ ∂ξ) := by field_simp [hξ.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hR (mul_nonneg (inv_nonneg.mpr hξ.le) (integral_nonneg fun _=>norm_nonneg _))
    have hD' : Tendsto (fun j=>dist (A x j) (f x)) atTop (𝓝 0) := by
      refine squeeze_zero (fun _=>dist_nonneg) hErr ?_
      simpa only [mul_zero] using (tendsto_const_nhds (x:=U*(2:ℝ)^(n+1)/c)).mul hDx
    exact tendsto_nhds_unique (hW x) (tendsto_iff_dist_tendsto_zero.mpr hD')
  · intro x
    have hT₀ := hTail x 0
    rw [pow_zero,mul_one,dist_comm] at hT₀
    rw [← Real.dist_0_eq_abs]
    exact (dist_triangle (W x) (A x 0) 0).trans (add_le_add hT₀ (by rw [Real.dist_0_eq_abs];exact hA₀ x))

end YauGap.Spectral
