module

public import YauGap.Sampling.LocalRadialCancellationCutoff
public import YauGap.Hodge.TraceField

/-! # Exact integrated identities for the three radial stationary rows -/

@[expose] public noncomputable section

namespace YauGap.Sampling

open Filter Function Set MeasureTheory Metric Geometry
open scoped ContDiff Topology ENNReal InnerProductSpace

variable {n : ℕ} {M : Set (E (n+2))}

def localCancellationDerivativePower (e b a : ℝ) (q : ℝ) : ℝ :=
  deriv (localCancellationCutoff e b) q*q^a

theorem localCancellationDerivativePower_continuous {e b : ℝ} (he : 0<e) (hb : 0<b) (a : ℝ) :
    Continuous (localCancellationDerivativePower e b a) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hq : q=0
  · subst q
    have hE : localCancellationDerivativePower e b a =ᶠ[𝓝 0] fun _=>0 := by
      filter_upwards [Iio_mem_nhds (show (0:ℝ)<e^2/4 by positivity)] with t ht
      rw [localCancellationDerivativePower,localCancellationCutoff_deriv_zero_below he hb ht,zero_mul]
    exact continuousAt_const.congr_of_eventuallyEq hE
  · exact ((localCancellationCutoff_smooth e b).of_le (show (1:ℕ∞ω)≤(∞:ℕ∞ω) by simp)).continuous_deriv_one.continuousAt.mul
      (Real.contDiffAt_rpow_const_of_ne (n:=1) hq).continuousAt

theorem localCancellationPower_shift {e b : ℝ} (he : 0<e) (hb : 0<b) (a : ℝ)
    {q : ℝ} (hq : 0≤q) :
    q*localCancellationPower e b a q = localCancellationPower e b (a+1) q := by
  by_cases H : q=0
  · rw [H,zero_mul,localCancellationPower,localCancellationCutoff_zero he hb (Or.inl (by positivity)),zero_mul]
  · unfold localCancellationPower
    rw [Real.rpow_add (lt_of_le_of_ne hq (Ne.symm H)),Real.rpow_one]
    ring

def radialTangentialSq (M : Set (E (n+2))) (p y : E (n+2)) : ℝ :=
  ‖surfaceTangent M y (y-p)‖^2

def radialNormalSq (M : Set (E (n+2))) (p y : E (n+2)) : ℝ :=
  volumeSquaredChord p y-radialTangentialSq M p y

def radialChordLinear (p h y : E (n+2)) : ℝ := ⟪h,y-p⟫_ℝ

def radialTangentLinear (M : Set (E (n+2))) (p h y : E (n+2)) : ℝ :=
  ⟪h,surfaceTangent M y (y-p)⟫_ℝ

theorem radialTangent_norm_le (hM : Hypersurface M) (p : E (n+2)) {y : E (n+2)} (hy:y∈M) :
    ‖surfaceTangent M y (y-p)‖≤‖y-p‖ := by
  obtain ⟨U,X,hX,u,hu,rfl⟩:=hM.2.2.2.1 y hy
  rw [surfaceTangent_eq_chart hX hu]
  exact Submodule.norm_starProjection_apply_le _ _

theorem radialNormalSq_nonneg (hM : Hypersurface M) (p : E (n+2)) {y:E (n+2)}
    (hy:y∈M) : 0≤radialNormalSq M p y := by
  change 0≤‖y-p‖^2-‖surfaceTangent M y (y-p)‖^2
  exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (radialTangent_norm_le hM p hy) _)

theorem radialTangentialSq_continuousOn (hM : Hypersurface M) (p : E (n+2)) :
    ContinuousOn (radialTangentialSq M p) M :=
  (Hodge.continuousOn_surfaceTangent_apply hM (continuous_id.sub continuous_const).continuousOn).norm.pow 2

theorem radialNormalSq_continuousOn (hM : Hypersurface M) (p : E (n+2)) :
    ContinuousOn (radialNormalSq M p) M :=
  (contDiff_volumeSquaredChord p).continuous.continuousOn.sub (radialTangentialSq_continuousOn hM p)

theorem radialChordLinear_continuous (p h : E (n+2)) : Continuous (radialChordLinear p h) :=
  continuous_const.inner (continuous_id.sub continuous_const)

theorem radialTangentLinear_continuousOn (hM : Hypersurface M) (p h : E (n+2)) :
    ContinuousOn (radialTangentLinear M p h) M :=
  continuousOn_const.inner (Hodge.continuousOn_surfaceTangent_apply hM
    (continuous_id.sub continuous_const).continuousOn)

theorem localCancellation_integrable (hM : Hypersurface M) {c:ℝ≥0∞} (hc:c≠⊤)
    {f:E (n+2)→ℝ} (hf:ContinuousOn f M) : Integrable f (c • surfaceMeasure M) :=
  (surface_integrable_of_continuousOn hM hf).smul_measure hc

def radialPowerWeight (e b a : ℝ) (p y : E (n+2)) : ℝ :=
  localCancellationPower e b a (volumeSquaredChord p y)

def radialDerivativeWeight (e b a : ℝ) (p y : E (n+2)) : ℝ :=
  localCancellationDerivativePower e b a (volumeSquaredChord p y)

theorem radialPowerWeight_continuous {e b : ℝ} (he:0<e) (hb:0<b) (a:ℝ) (p:E (n+2)) :
    Continuous (radialPowerWeight e b a p) :=
  (localCancellationPower_smooth he hb a).continuous.comp (contDiff_volumeSquaredChord p).continuous

theorem radialDerivativeWeight_continuous {e b : ℝ} (he:0<e) (hb:0<b) (a:ℝ) (p:E (n+2)) :
    Continuous (radialDerivativeWeight e b a p) :=
  (localCancellationDerivativePower_continuous he hb a).comp (contDiff_volumeSquaredChord p).continuous

theorem radialPowerWeight_shift {e b : ℝ} (he:0<e) (hb:0<b) (a:ℝ) (p y:E (n+2)) :
    volumeSquaredChord p y*radialPowerWeight e b a p y=radialPowerWeight e b (a+1) p y :=
  localCancellationPower_shift he hb a (sq_nonneg _)

theorem radialPowerWeight_deriv {e b : ℝ} (he:0<e) (hb:0<b) (a:ℝ) (p y:E (n+2)) :
    deriv (localCancellationPower e b a) (volumeSquaredChord p y) =
      radialDerivativeWeight e b a p y+a*radialPowerWeight e b (a-1) p y :=
  by
    rw [localCancellationPower_deriv he hb a]
    unfold radialDerivativeWeight radialPowerWeight localCancellationDerivativePower localCancellationPower
    ring

/-- Row one, in squared chord radius, with exact endpoint derivative and
lower-order spherical curvature terms. -/
theorem localCancellation_row_one (hM : Hypersurface M) (p:E (n+2)) (hp:‖p‖=1)
    {c:ℝ≥0∞} (hc:c≠⊤) {e b:ℝ} (he:0<e) (hb:0<b) :
    let μ := c • surfaceMeasure M
    let a := -(n:ℝ)/2
    (n:ℝ)*(∫ y,radialPowerWeight e b (a-1) p y*radialNormalSq M p y∂μ) =
      (n:ℝ)/2*(∫ y,radialPowerWeight e b (a+1) p y∂μ) -
        2*(∫ y,radialDerivativeWeight e b a p y*radialTangentialSq M p y∂μ) := by
  dsimp only
  let μ := c • surfaceMeasure M
  let a := -(n:ℝ)/2
  let U (y:E (n+2)) := radialPowerWeight e b (a-1) p y*radialNormalSq M p y
  let V (y:E (n+2)) := radialPowerWeight e b (a+1) p y
  let W (y:E (n+2)) := radialDerivativeWeight e b a p y*radialTangentialSq M p y
  let F (y:E (n+2)) := localCancellationPower e b a (volumeSquaredChord p y) *
    ((n:ℝ)*(2-volumeSquaredChord p y))
  let G (y:E (n+2)) := deriv (localCancellationPower e b a) (volumeSquaredChord p y) *
    ‖surfaceGradient M (volumeSquaredChord p) y‖^2
  have hU : Integrable U μ := localCancellation_integrable hM hc
    ((radialPowerWeight_continuous he hb _ p).continuousOn.mul (radialNormalSq_continuousOn hM p))
  have hV : Integrable V μ := localCancellation_integrable hM hc (radialPowerWeight_continuous he hb _ p).continuousOn
  have hW : Integrable W μ := localCancellation_integrable hM hc
    ((radialDerivativeWeight_continuous he hb _ p).continuousOn.mul (radialTangentialSq_continuousOn hM p))
  have hF : Integrable F μ := localCancellation_integrable hM hc
    (((localCancellationPower_smooth he hb a).continuous.comp (contDiff_volumeSquaredChord p).continuous).mul
      (continuous_const.mul (continuous_const.sub (contDiff_volumeSquaredChord p).continuous))).continuousOn
  have hG : Integrable G μ := localCancellation_integrable hM hc
    ((((localCancellationPower_smooth he hb a).of_le (show (1:ℕ∞ω)≤(∞:ℕ∞ω) by simp)).continuous_deriv_one.comp
      (contDiff_volumeSquaredChord p).continuous).continuousOn.mul
      ((continuousOn_surfaceGradient hM.2.2.2.1 ((contDiff_volumeSquaredChord p).of_le (by simp))).norm.pow 2))
  have hEq : (fun y=>(n:ℝ)*U y-(n:ℝ)/2*V y+2*W y) = fun y=>(1/2:ℝ)*(F y+G y) := by
    funext y
    dsimp only [U,V,W,F,G]
    rw [radialPowerWeight_deriv he hb a p y,local_surfaceGradient_chord,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (by norm_num:(0:ℝ)≤2),mul_pow]
    change (n:ℝ)*(radialPowerWeight e b (a-1) p y*(volumeSquaredChord p y-radialTangentialSq M p y)) -
      (n:ℝ)/2*radialPowerWeight e b (a+1) p y + 2*(radialDerivativeWeight e b a p y*radialTangentialSq M p y) =
      1/2*(radialPowerWeight e b a p y*((n:ℝ)*(2-volumeSquaredChord p y)) +
        (radialDerivativeWeight e b a p y+a*radialPowerWeight e b (a-1) p y)*(2^2*radialTangentialSq M p y))
    have h₁ := radialPowerWeight_shift he hb a p y
    have h₂ := radialPowerWeight_shift he hb (a-1) p y
    rw [sub_add_cancel] at h₂
    dsimp only [a]
    nlinarith only [congrArg (fun t:ℝ=> (n:ℝ)*t) h₁,congrArg (fun t:ℝ=> (n:ℝ)*t) h₂]
  have hI := congrArg (fun f:E (n+2)→ℝ=>∫y,f y∂μ) hEq
  change (∫ y, (((fun z=>(n:ℝ)*U z)-(fun z=>(n:ℝ)/2*V z))+(fun z=>2*W z)) y∂μ) =
    (∫ y, (1/2:ℝ)*(F+G) y∂μ) at hI
  rw [integral_add' ((hU.const_mul _).sub (hV.const_mul _)) (hW.const_mul _),
    integral_sub' (hU.const_mul _) (hV.const_mul _), integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const_mul,integral_add' hF hG] at hI
  have hS : (∫ y,F y∂μ)= -(∫ y,G y∂μ) :=
    integral_volumeSquaredChord_radial_test hM p hp c _ (localCancellationPower_smooth he hb a)
  change (n:ℝ)*(∫ y,U y∂μ)=(n:ℝ)/2*(∫ y,V y∂μ)-2*(∫ y,W y∂μ)
  linarith only [hS,hI]


/-- Row two: the tangential projection of the differentiated kernel. -/
theorem localCancellation_row_two (hM : Hypersurface M) (p h:E (n+2))
    {c:ℝ≥0∞} (hc:c≠⊤) {e b:ℝ} (he:0<e) (hb:0<b) :
    let μ := c • surfaceMeasure M
    let a := (1-(n:ℝ))/2
    ((n:ℝ)-1)*(∫ y,radialPowerWeight e b (a-1) p y*radialTangentLinear M p h y∂μ) =
      2*(∫ y,radialDerivativeWeight e b a p y*radialTangentLinear M p h y∂μ) -
        (n:ℝ)*(∫ y,radialPowerWeight e b a p y*⟪h,y⟫_ℝ∂μ) := by
  dsimp only
  let μ := c • surfaceMeasure M
  let a := (1-(n:ℝ))/2
  let U (y:E (n+2)) := radialPowerWeight e b (a-1) p y*radialTangentLinear M p h y
  let V (y:E (n+2)) := radialDerivativeWeight e b a p y*radialTangentLinear M p h y
  let W (y:E (n+2)) := radialPowerWeight e b a p y*⟪h,y⟫_ℝ
  let F (y:E (n+2)) := 2*deriv (localCancellationPower e b a) (volumeSquaredChord p y)*
    ⟪h,surfaceTangent M y (y-p)⟫_ℝ
  have hU : Integrable U μ := localCancellation_integrable hM hc
    ((radialPowerWeight_continuous he hb _ p).continuousOn.mul (radialTangentLinear_continuousOn hM p h))
  have hV : Integrable V μ := localCancellation_integrable hM hc
    ((radialDerivativeWeight_continuous he hb _ p).continuousOn.mul (radialTangentLinear_continuousOn hM p h))
  have hW : Integrable W μ := localCancellation_integrable hM hc
    ((radialPowerWeight_continuous he hb _ p).continuousOn.mul (innerSL ℝ h).continuous.continuousOn)
  have hF : Integrable F μ := localCancellation_integrable hM hc
    ((continuousOn_const.mul (((localCancellationPower_smooth he hb a).of_le
      (show (1:ℕ∞ω)≤(∞:ℕ∞ω) by simp)).continuous_deriv_one.comp
      (contDiff_volumeSquaredChord p).continuous).continuousOn).mul (radialTangentLinear_continuousOn hM p h))
  have hEq : (fun y=>((n:ℝ)-1)*U y-2*V y) = fun y=>-F y := by
    funext y
    dsimp only [U,V,F,radialTangentLinear]
    rw [radialPowerWeight_deriv he hb a p y]
    dsimp only [a]
    ring
  have hI := congrArg (fun f:E (n+2)→ℝ=>∫ y,f y∂μ) hEq
  change (∫ y,((fun z=>((n:ℝ)-1)*U z)-(fun z=>2*V z)) y∂μ) =
    (∫ y,-F y∂μ) at hI
  rw [integral_sub' (hU.const_mul _) (hV.const_mul _),integral_const_mul,integral_const_mul,integral_neg] at hI
  have hS : (∫ y,F y∂μ)=(n:ℝ)*(∫ y,W y∂μ) :=
    local_radial_stationary_linear hM p h c _ (localCancellationPower_smooth he hb a)
  change ((n:ℝ)-1)*(∫ y,U y∂μ)=2*(∫ y,V y∂μ)-(n:ℝ)*(∫ y,W y∂μ)
  linarith only [hS,hI]

/-- Row three: the perpendicular part, controlled by the positive first row. -/
theorem localCancellation_row_three (hM : Hypersurface M) (p h:E (n+2)) (hp:‖p‖=1)
    {c:ℝ≥0∞} (hc:c≠⊤) {e b:ℝ} (he:0<e) (hb:0<b) :
    let μ := c • surfaceMeasure M
    let a := (-(n:ℝ)-1)/2
    (∫ y,radialPowerWeight e b a p y*(radialChordLinear p h y-radialTangentLinear M p h y)∂μ) =
      ((n:ℝ)+1)*(∫ y,radialPowerWeight e b (a-1) p y*radialChordLinear p h y*radialNormalSq M p y∂μ) +
      2*(∫ y,radialDerivativeWeight e b a p y*radialChordLinear p h y*radialTangentialSq M p y∂μ) -
      (n:ℝ)/2*(∫ y,radialPowerWeight e b (a+1) p y*radialChordLinear p h y∂μ) := by
  dsimp only
  let μ := c • surfaceMeasure M
  let a := (-(n:ℝ)-1)/2
  let U (y:E (n+2)) := radialPowerWeight e b a p y*(radialChordLinear p h y-radialTangentLinear M p h y)
  let V (y:E (n+2)) := radialPowerWeight e b (a-1) p y*radialChordLinear p h y*radialNormalSq M p y
  let W (y:E (n+2)) := radialDerivativeWeight e b a p y*radialChordLinear p h y*radialTangentialSq M p y
  let Q (y:E (n+2)) := radialPowerWeight e b (a+1) p y*radialChordLinear p h y
  let F (y:E (n+2)) := 4*deriv (localCancellationPower e b a) (volumeSquaredChord p y)*
    ⟪h,y-p⟫_ℝ*‖surfaceTangent M y (y-p)‖^2+
    2*localCancellationPower e b a (volumeSquaredChord p y)*⟪h,surfaceTangent M y (y-p)⟫_ℝ
  let G (y:E (n+2)) := localCancellationPower e b a (volumeSquaredChord p y)*⟪h,y-p⟫_ℝ*
    ((n:ℝ)*(2-volumeSquaredChord p y))
  have hL := (radialChordLinear_continuous p h).continuousOn (s:=M)
  have hT := radialTangentLinear_continuousOn hM p h
  have hN := radialNormalSq_continuousOn hM p
  have hP := radialTangentialSq_continuousOn hM p
  have hU : Integrable U μ := localCancellation_integrable hM hc
    ((radialPowerWeight_continuous he hb _ p).continuousOn.mul (hL.sub hT))
  have hV : Integrable V μ := localCancellation_integrable hM hc
    (((radialPowerWeight_continuous he hb _ p).continuousOn.mul hL).mul hN)
  have hW : Integrable W μ := localCancellation_integrable hM hc
    (((radialDerivativeWeight_continuous he hb _ p).continuousOn.mul hL).mul hP)
  have hQ : Integrable Q μ := localCancellation_integrable hM hc
    ((radialPowerWeight_continuous he hb _ p).continuousOn.mul hL)
  have hA : Continuous (fun y:E (n+2)=>localCancellationPower e b a (volumeSquaredChord p y)) :=
    radialPowerWeight_continuous he hb a p
  have hD : Continuous (fun y:E (n+2)=>deriv (localCancellationPower e b a) (volumeSquaredChord p y)) :=
    ((localCancellationPower_smooth he hb a).of_le (show (1:ℕ∞ω)≤(∞:ℕ∞ω) by simp)).continuous_deriv_one.comp
      (contDiff_volumeSquaredChord p).continuous
  have hF : Integrable F μ := localCancellation_integrable hM hc
    ((((continuousOn_const.mul hD.continuousOn).mul hL).mul hP).add
      ((continuousOn_const.mul hA.continuousOn).mul hT))
  have hG : Integrable G μ := localCancellation_integrable hM hc
    ((hA.continuousOn.mul hL).mul
      (continuous_const.mul (continuous_const.sub (contDiff_volumeSquaredChord p).continuous)).continuousOn)
  have hEq : (fun y=> U y-((n:ℝ)+1)*V y-2*W y+(n:ℝ)/2*Q y) =
      fun y=>-(1/2:ℝ)*(F y+G y) := by
    funext y
    dsimp only [U,V,W,Q,F,G]
    rw [radialPowerWeight_deriv he hb a p y]
    change radialPowerWeight e b a p y*(radialChordLinear p h y-radialTangentLinear M p h y) -
      ((n:ℝ)+1)*(radialPowerWeight e b (a-1) p y*radialChordLinear p h y*
        (volumeSquaredChord p y-radialTangentialSq M p y)) -
      2*(radialDerivativeWeight e b a p y*radialChordLinear p h y*radialTangentialSq M p y) +
      (n:ℝ)/2*(radialPowerWeight e b (a+1) p y*radialChordLinear p h y) =
      -(1/2:ℝ)*(4*(radialDerivativeWeight e b a p y+a*radialPowerWeight e b (a-1) p y)*
          radialChordLinear p h y*radialTangentialSq M p y +
        2*radialPowerWeight e b a p y*radialTangentLinear M p h y +
        radialPowerWeight e b a p y*radialChordLinear p h y*((n:ℝ)*(2-volumeSquaredChord p y)))
    have h₁ := radialPowerWeight_shift he hb a p y
    have h₂ := radialPowerWeight_shift he hb (a-1) p y
    rw [sub_add_cancel] at h₂
    have h₃ := congrArg (fun t:ℝ=> t*radialChordLinear p h y) h₂
    have h₄ := congrArg (fun t:ℝ=> (n:ℝ)*t*radialChordLinear p h y) h₂
    have h₅ := congrArg (fun t:ℝ=> (n:ℝ)*t*radialChordLinear p h y) h₁
    dsimp only [a]
    nlinarith only [h₃,h₄,h₅]
  have hI := congrArg (fun f:E (n+2)→ℝ=>∫y,f y∂μ) hEq
  change (∫ y,(((U-(fun z=>((n:ℝ)+1)*V z))-(fun z=>2*W z))+
    (fun z=>(n:ℝ)/2*Q z)) y∂μ)=(∫ y,-(1/2:ℝ)*(F+G) y∂μ) at hI
  rw [integral_add' ((hU.sub (hV.const_mul _)).sub (hW.const_mul _)) (hQ.const_mul _),
    integral_sub' (hU.sub (hV.const_mul _)) (hW.const_mul _),integral_sub' hU (hV.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_const_mul,integral_add' hF hG] at hI
  have hS : (∫ y,F y∂μ)= -(∫ y,G y∂μ) :=
    local_radial_stationary_mixed hM p h hp c _ (localCancellationPower_smooth he hb a)
  change (∫ y,U y∂μ)=((n:ℝ)+1)*(∫ y,V y∂μ)+2*(∫ y,W y∂μ)-(n:ℝ)/2*(∫ y,Q y∂μ)
  linarith only [hS,hI]

end YauGap.Sampling
