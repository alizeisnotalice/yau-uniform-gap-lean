module

public import YauGap.Sampling.LocalRadialCancellationEstimate

/-! # Uniform scalar directional cancellation for the actual radial cutoff -/

@[expose] public noncomputable section

namespace YauGap.Sampling

open Filter Set Function MeasureTheory Metric Geometry
open scoped ENNReal InnerProductSpace Topology

variable {n : ℕ} {M : Set (E (n+2))}

theorem localCancellation_finite_measure (hM:Hypersurface M) {c:ℝ≥0∞} (hc:c≠⊤) :
    IsFiniteMeasure (c • surfaceMeasure M) := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  constructor
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)

theorem localCancellation_weight_integral (hM:Hypersurface M) (p:E (n+2))
    {c:ℝ≥0∞} (hc:c≠⊤) {K R e b a m d:ℝ} (hK:0≤K) (hR:0<R) (hR₁:R≤1)
    (he:0<e) (hb:0<b) (hbR:b≤R) (hd:0≤d) (hnd:1≤(n:ℝ)-d)
    (hExp:2*a+m= -d)
    (hGrowth:∀s:ℝ,0<s→s≤R→(c • surfaceMeasure M).real (closedBall p s)≤K*s^n)
    (F:E (n+2)→ℝ) (hF:ContinuousOn F M) (hPoint:∀y∈M,|F y|≤dist y p ^ m) :
    |∫ y,radialPowerWeight e b a p y*F y ∂(c • surfaceMeasure M)|≤K*2^n := by
  let μ := c • surfaceMeasure M
  let : IsFiniteMeasure μ := localCancellation_finite_measure hM hc
  apply localCancellation_dyadic_abs_bound μ n p hK hR hR₁ hd hnd hGrowth
  · exact localCancellation_integrable hM hc ((radialPowerWeight_continuous he hb _ p).continuousOn.mul hF)
  · have hAE : ∀ᵐ y∂μ, y∈M := Measure.ae_smul_measure (ae_restrict_mem hM.1.measurableSet) c
    filter_upwards [hAE] with y hy
    exact localCancellation_weight_abs_mul he hb hbR hExp p y (F y) (hPoint y hy)

theorem localCancellation_derivative_integral (hM:Hypersurface M) (p:E (n+2))
    {c:ℝ≥0∞} (hc:c≠⊤) {K D R e b a m:ℝ} (hK:0≤K) (hD:0≤D)
    (hDbound:∀t,|deriv Real.smoothTransition t|≤D)
    (he:0<e) (hb:0<b) (heR:e≤R) (hbR:b≤R) (hExp:2*a+m=2-(n:ℝ))
    (hGrowth:∀s:ℝ,0<s→s≤R→(c • surfaceMeasure M).real (closedBall p s)≤K*s^n)
    (F:E (n+2)→ℝ) (hF:ContinuousOn F M) (hPoint:∀y∈M,|F y|≤dist y p ^ m) :
    |∫ y,radialDerivativeWeight e b a p y*F y ∂(c • surfaceMeasure M)|≤4*D*2^n*K := by
  let μ := c • surfaceMeasure M
  let : IsFiniteMeasure μ := localCancellation_finite_measure hM hc
  refine (localCancellation_two_shell_abs_bound μ n p hK
    (show 0≤2*D*2^n by positivity) he hb (hGrowth _ he heR) (hGrowth _ hb hbR) _
    (localCancellation_integrable hM hc ((radialDerivativeWeight_continuous he hb _ p).continuousOn.mul hF)) ?_).trans_eq (by ring)
  have hAE : ∀ᵐ y∂μ, y∈M := Measure.ae_smul_measure (ae_restrict_mem hM.1.measurableSet) c
  filter_upwards [hAE] with y hy
  exact localCancellation_derivative_abs_mul he hb hD hDbound hExp p y (F y) (hPoint y hy)

theorem radialPowerWeight_nonneg {e b a:ℝ} (p y:E (n+2)) :
    0≤radialPowerWeight e b a p y := by
  unfold radialPowerWeight localCancellationPower
  exact mul_nonneg (localCancellationCutoff_range _ _ _).1 (Real.rpow_nonneg (sq_nonneg _) _)

theorem localCancellation_normal_term_domination (hM:Hypersurface M)
    (p h:E (n+2)) (hh:‖h‖=1)
    {e b a z:ℝ} (he:0<e) (hb:0<b) (hExp:2*a+1=2*z)
    {y:E (n+2)} (hy:y∈M) :
    |radialPowerWeight e b a p y*radialChordLinear p h y*radialNormalSq M p y| ≤
      radialPowerWeight e b z p y*radialNormalSq M p y := by
  rw [abs_mul,abs_mul,abs_of_nonneg (radialPowerWeight_nonneg p y),
    abs_of_nonneg (radialNormalSq_nonneg hM p hy)]
  apply mul_le_mul_of_nonneg_right _ (radialNormalSq_nonneg hM p hy)
  let ρ := dist y p
  let q := volumeSquaredChord p y
  have hq : q=ρ^2 := by change ‖y-p‖^2=(dist y p)^2; rw [dist_eq_norm]
  by_cases H : ρ=0
  · have hq₀ : q=0 := by rw [hq,H]; norm_num
    change localCancellationCutoff e b q*q^a*|radialChordLinear p h y|≤
      localCancellationCutoff e b q*q^z
    rw [hq₀,localCancellationCutoff_zero he hb (Or.inl (by positivity)),zero_mul,zero_mul,zero_mul]
  · have hρ : 0<ρ := lt_of_le_of_ne dist_nonneg (Ne.symm H)
    calc
      _ ≤ radialPowerWeight e b a p y*ρ :=
        mul_le_mul_of_nonneg_left (radialChordLinear_abs_le p h hh y) (radialPowerWeight_nonneg p y)
      _ = localCancellationCutoff e b q * (ρ^(2*a)*ρ^(1:ℝ)) := by
        change localCancellationCutoff e b q*q^a*ρ=_
        rw [show q^a=ρ^(2*a) from localCancellation_rpow_squared p y a,Real.rpow_one]
        ring
      _ = _ := by rw [←Real.rpow_add hρ,hExp,← localCancellation_rpow_squared p y z]; rfl

/-- The all-scales directional cutoff cancellation, derived from actual
stationarity and the positive first row. -/
theorem localCancellation_scalar_cutoff (hn:2≤n)
    {D:ℝ} (hD:0<D) (hDbound:∀ t,|deriv Real.smoothTransition t|≤D)
    (hM:Hypersurface M) (p h:E (n+2)) (hp:‖p‖=1) (hh:‖h‖=1)
    {c:ℝ≥0∞} (hc:c≠⊤) {K R e b:ℝ} (hK:0≤K) (hR:0<R) (hR₁:R≤1)
    (he:0<e) (heb:e<b) (hbR:b≤R)
    (hGrowth:∀s:ℝ,0<s→s≤R→(c • surfaceMeasure M).real (closedBall p s)≤K*s^n) :
    |∫ y,radialPowerWeight e b ((-(n:ℝ)-1)/2) p y*radialChordLinear p h y ∂(c • surfaceMeasure M)|≤
      ((3*(n:ℝ)+3)*2^n+((n:ℝ)+5)*4*D*2^n)*K := by
  let μ := c • surfaceMeasure M
  let B := K*2^n
  let H := 4*D*2^n*K
  let a₁ := -(n:ℝ)/2
  let a₂ := (1-(n:ℝ))/2
  let a₃ := (-(n:ℝ)-1)/2
  let A := ∫ y,radialPowerWeight e b (a₁-1) p y*radialNormalSq M p y∂μ
  let T := ∫ y,radialPowerWeight e b (a₂-1) p y*radialTangentLinear M p h y∂μ
  let U := ∫ y,radialPowerWeight e b a₃ p y*(radialChordLinear p h y-radialTangentLinear M p h y)∂μ
  let : IsFiniteMeasure μ := localCancellation_finite_measure hM hc
  have hb : 0<b := he.trans heb
  have heR := heb.le.trans hbR
  have hnn : 2≤(n:ℝ) := by exact_mod_cast hn
  have hB : 0≤B := by dsimp [B]; positivity
  have hH : 0≤H := by dsimp [H]; positivity
  have hAE : ∀ᵐ y∂μ,y∈M := Measure.ae_smul_measure (ae_restrict_mem hM.1.measurableSet) c
  have hA : 0≤A := by
    apply integral_nonneg_of_ae
    filter_upwards [hAE] with y hy
    exact mul_nonneg (radialPowerWeight_nonneg p y) (radialNormalSq_nonneg hM p hy)
  have hS₁ : (n:ℝ)*A = (n:ℝ)/2*(∫ y,radialPowerWeight e b (a₁+1) p y∂μ) -
        2*(∫ y,radialDerivativeWeight e b a₁ p y*radialTangentialSq M p y∂μ) :=
    localCancellation_row_one hM p hp hc he hb
  have h₁ : |∫ y,radialPowerWeight e b (a₁+1) p y∂μ|≤B := by
    have H₁ := localCancellation_weight_integral hM p hc hK hR hR₁ he hb hbR
      (d:=(n:ℝ)-2) (m:=0) (by linarith) (by linarith) (show 2*(a₁+1)+0 = -((n:ℝ)-2) by dsimp [a₁]; ring)
      hGrowth (fun _=>(1:ℝ)) continuousOn_const (fun _ _=>by simp)
    simpa only [mul_one] using H₁
  have hD₁ : |∫y,radialDerivativeWeight e b a₁ p y*radialTangentialSq M p y∂μ|≤H :=
    localCancellation_derivative_integral hM p hc hK hD.le hDbound he hb heR hbR
      (m:=2) (show 2*a₁+2=2-(n:ℝ) by dsimp [a₁];ring) hGrowth _
      (radialTangentialSq_continuousOn hM p) (fun y hy=>radialTangentialSq_le_dist_sq hM p hy)
  have hA' : A≤B+H := by
    have hU := mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans h₁) (show 0≤(n:ℝ)/2 by positivity)
    have hD := neg_abs_le _ |>.trans' (neg_le_neg hD₁)
    have hI : (n:ℝ)*A≤(n:ℝ)/2*B+2*H := by linarith only [hS₁,hU,hD]
    apply (mul_le_mul_iff_left₀ (show 0<(n:ℝ) by linarith)).mp
    nlinarith only [hI,mul_nonneg (show 0≤(n:ℝ)-2 by linarith) hH,
      mul_nonneg (show 0≤(n:ℝ) by positivity) hB]
  have hTshape : a₂-1=a₃ := by dsimp [a₂,a₃];ring
  have hS₂ : ((n:ℝ)-1)*T = 2*(∫ y,radialDerivativeWeight e b a₂ p y*radialTangentLinear M p h y∂μ) -
      (n:ℝ)*(∫ y,radialPowerWeight e b a₂ p y*⟪h,y⟫_ℝ∂μ) :=
    localCancellation_row_two hM p h hc he hb
  have h₂ : |∫y,radialPowerWeight e b a₂ p y*⟪h,y⟫_ℝ∂μ|≤B := by
    apply localCancellation_weight_integral hM p hc hK hR hR₁ he hb hbR
      (d:=(n:ℝ)-1) (m:=0) (by linarith) (by linarith)
      (show 2*a₂+0 = -((n:ℝ)-1) by dsimp [a₂];ring) hGrowth _
      (innerSL ℝ h).continuous.continuousOn
    intro y hy
    change |⟪h,y⟫_ℝ|≤dist y p^(0:ℝ)
    simpa only [hh,hM.2.2.1 y hy,one_mul,Real.rpow_zero] using abs_real_inner_le_norm h y
  have hD₂ : |∫y,radialDerivativeWeight e b a₂ p y*radialTangentLinear M p h y∂μ|≤H :=
    localCancellation_derivative_integral hM p hc hK hD.le hDbound he hb heR hbR
      (m:=1) (show 2*a₂+1=2-(n:ℝ) by dsimp [a₂];ring) hGrowth _
      (radialTangentLinear_continuousOn hM p h) (fun y hy=>by
        rw [Real.rpow_one]; exact radialTangentLinear_abs_le hM p h hh hy)
  have hT' : |T|≤2*H+(n:ℝ)*B := by
    have hAbs := congrArg abs hS₂
    rw [abs_mul,abs_of_nonneg (by linarith only [hnn] : 0≤(n:ℝ)-1)] at hAbs
    have hL : |2*(∫y,radialDerivativeWeight e b a₂ p y*radialTangentLinear M p h y∂μ)|≤2*H := by
      rw [abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]; exact mul_le_mul_of_nonneg_left hD₂ (by norm_num)
    have hR : |(n:ℝ)*(∫y,radialPowerWeight e b a₂ p y*⟪h,y⟫_ℝ∂μ)|≤(n:ℝ)*B := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]; exact mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)
    have H₁ := (abs_sub _ _).trans (add_le_add hL hR)
    have hI := hAbs.le.trans H₁
    exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith only [hnn])).trans hI
  have hS₃ : U = ((n:ℝ)+1)*(∫y,radialPowerWeight e b (a₃-1) p y*radialChordLinear p h y*radialNormalSq M p y∂μ) +
        2*(∫y,radialDerivativeWeight e b a₃ p y*radialChordLinear p h y*radialTangentialSq M p y∂μ) -
        (n:ℝ)/2*(∫y,radialPowerWeight e b (a₃+1) p y*radialChordLinear p h y∂μ) :=
    localCancellation_row_three hM p h hp hc he hb
  have hV₃ : |∫y,radialPowerWeight e b (a₃-1) p y*radialChordLinear p h y*radialNormalSq M p y∂μ|≤A := by
    have hi : Integrable (fun y=>radialPowerWeight e b (a₃-1) p y*radialChordLinear p h y*radialNormalSq M p y) μ :=
      localCancellation_integrable hM hc (((radialPowerWeight_continuous he hb _ p).continuousOn.mul
        (radialChordLinear_continuous p h).continuousOn).mul (radialNormalSq_continuousOn hM p))
    have hi' : Integrable (fun y=>radialPowerWeight e b (a₁-1) p y*radialNormalSq M p y) μ :=
      localCancellation_integrable hM hc ((radialPowerWeight_continuous he hb _ p).continuousOn.mul (radialNormalSq_continuousOn hM p))
    refine abs_integral_le_integral_abs.trans (integral_mono_ae hi.abs hi' ?_)
    filter_upwards [hAE] with y hy
    exact localCancellation_normal_term_domination hM p h hh he hb
      (show 2*(a₃-1)+1=2*(a₁-1) by dsimp [a₁,a₃];ring) hy
  have h₃ : |∫y,radialPowerWeight e b (a₃+1) p y*radialChordLinear p h y∂μ|≤B := by
    apply localCancellation_weight_integral hM p hc hK hR hR₁ he hb hbR
      (d:=(n:ℝ)-2) (m:=1) (by linarith) (by linarith)
      (show 2*(a₃+1)+1 = -((n:ℝ)-2) by dsimp [a₃];ring) hGrowth _
      (radialChordLinear_continuous p h).continuousOn
    intro y hy
    rw [Real.rpow_one]
    exact radialChordLinear_abs_le p h hh y
  have hD₃ : |∫y,radialDerivativeWeight e b a₃ p y*radialChordLinear p h y*radialTangentialSq M p y∂μ|≤H := by
    have heq : (fun y=>radialDerivativeWeight e b a₃ p y*radialChordLinear p h y*radialTangentialSq M p y) =
        fun y=>radialDerivativeWeight e b a₃ p y*(radialChordLinear p h y*radialTangentialSq M p y) := by
      funext; ring
    rw [heq]
    exact localCancellation_derivative_integral hM p hc hK hD.le hDbound he hb heR hbR
      (m:=3) (show 2*a₃+3=2-(n:ℝ) by dsimp [a₃];ring) hGrowth _
      ((radialChordLinear_continuous p h).continuousOn.mul (radialTangentialSq_continuousOn hM p))
      (fun y hy=>radialChordTangential_abs_le_dist_cube hM p h hh hy)
  have hU' : |U|≤((n:ℝ)+1)*(B+H)+2*H+(n:ℝ)/2*B := by
    rw [hS₃]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1)]
      exact mul_le_mul_of_nonneg_left (hV₃.trans hA') (by positivity)
    · rw [abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
      exact mul_le_mul_of_nonneg_left hD₃ (by norm_num)
    · rw [abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)/2)]
      exact mul_le_mul_of_nonneg_left h₃ (by positivity)
  have hI : (∫y,radialPowerWeight e b a₃ p y*radialChordLinear p h y∂μ)=U+T := by
    have hL : Integrable (fun y=>radialPowerWeight e b a₃ p y*radialChordLinear p h y) μ :=
      localCancellation_integrable hM hc ((radialPowerWeight_continuous he hb _ p).continuousOn.mul
        (radialChordLinear_continuous p h).continuousOn)
    have hT : Integrable (fun y=>radialPowerWeight e b a₃ p y*radialTangentLinear M p h y) μ :=
      localCancellation_integrable hM hc ((radialPowerWeight_continuous he hb _ p).continuousOn.mul
        (radialTangentLinear_continuousOn hM p h))
    have hE : U=(∫y,radialPowerWeight e b a₃ p y*radialChordLinear p h y∂μ)-
        (∫y,radialPowerWeight e b a₃ p y*radialTangentLinear M p h y∂μ) := by
      dsimp only [U]
      simp_rw [mul_sub]
      change (∫y, ((fun z=>radialPowerWeight e b a₃ p z*radialChordLinear p h z)-
        (fun z=>radialPowerWeight e b a₃ p z*radialTangentLinear M p h z)) y∂μ)=_
      exact integral_sub' hL hT
    have hE' : T=(∫y,radialPowerWeight e b a₃ p y*radialTangentLinear M p h y∂μ) := by
      dsimp only [T]; rw [hTshape]
    linarith only [hE,hE']
  change |∫y,radialPowerWeight e b a₃ p y*radialChordLinear p h y∂μ|≤_
  rw [hI]
  have H₀ := (abs_add_le U T).trans (add_le_add hU' hT')
  have H₁ : |U+T|≤(3*(n:ℝ)+3)*B+((n:ℝ)+5)*H := by
    nlinarith only [H₀,hB,mul_nonneg (Nat.cast_nonneg n) hB]
  dsimp only [B,H] at H₁
  convert H₁ using 1
  ring

end YauGap.Sampling
