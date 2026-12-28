module

public import YauGap.Rotation.ProjectorVariableActualBallChart
public import YauGap.Rotation.ProjectorVariableActualTraceExtension
public import YauGap.Rotation.ProjectorVariableActualProduct

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Sampling

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem projectorVariable_radial_continuousOn_sphere {Y:V→V} (hY:ContDiff ℝ ∞ Y):
    ContinuousOn (radialTangentField Y) (unitSphere n):=by
  intro q hq
  have hq0:q≠0:=by intro h;change ‖q‖=1 at hq;simp [h] at hq
  exact (contDiffAt_radialTangentField hq0 hY.contDiffAt).continuousAt.continuousWithinAt

theorem projectorVariable_integrable_sphere_supported {F:Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f:V→F} (hf:ContinuousOn f (unitSphere n)) {μ:Measure V} [IsFiniteMeasure μ]
    (hμ:∀ᵐ q∂μ,q∈unitSphere n): Integrable (fun q=>‖f q‖^2) μ:=by
  have h:Integrable (fun q=>‖f q‖^2) (μ.restrict (unitSphere n)):=(hf.norm.pow 2).integrableOn_compact (isCompact_unitSphere n)
  rw [Measure.restrict_eq_self_of_ae_mem hμ] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- Actual local vector smoothing in the ordinary squared norm and physical
measure notation of the projector-removal estimate. Uniform dimensional
constants control both trace terms, the smoothed supremum, and the true
covariant jet (not a surrogate Euclidean H¹ norm). -/
theorem projectorVariable_vector_ball_smoothing_real (n:ℕ):
    ∃C>0,∀ {x:LocalAmbient n},‖x‖=1 → ∀ {Y:LocalAmbient n→LocalAmbient n},ContDiff ℝ ∞ Y →
    ∀ {R r ε κ L:ℝ},0<R → 0<r → 0<ε → ε≤1 → 0≤κ →
      R+ε*r≤1/16 → 0≤L → L<1/2 →
      (∀q∈unitSphere n,q∉ball x R → radialTangentField Y q=0) →
      ∀ {μ:Measure (LocalAmbient n)} [IsFiniteMeasure μ],(∀ᵐ q∂μ,q∈unitSphere n) →
      (∀q∈unitSphere n∩closedBall x L,∀l,0<l→l≤6*r→μ (ball q l)≤ENNReal.ofReal (κ*l^n)) →
      let A:=∫ q,‖radialTangentField Y q‖^2∂sphereVolume n
      let B:=∫ q,‖oneFormJetRep Y q‖^2∂sphereVolume n
      ∃Z:LocalAmbient n→LocalAmbient n,ContDiff ℝ ∞ Z ∧
        (∀q∈unitSphere n,q∉closedBall x (2*(R+ε*r))→Z q=0) ∧
        (∫ q,‖radialTangentField Z q‖^2∂sphereVolume n)≤C*A ∧
        (∫ q,‖oneFormJetRep Z q‖^2∂sphereVolume n)≤C*(A+B) ∧
        (∫ q in closedBall x L,‖Z q-radialTangentField Y q‖^2∂μ)≤C*ε*κ*r*B ∧
        (∀q,(ε*r)^(n+1)*‖Z q‖^2≤C*A) ∧
        (∫ q in closedBall x L,‖Z q‖^2∂μ)≤C*κ*(A/r+r*B) := by
  let d:ℝ:=n+2
  let v:ℝ:=(volumeChartUnitBall (n+1)).toReal
  have hv:0<v:=ENNReal.toReal_pos (volumeChartUnitBall_pos _).ne' (volumeChartUnitBall_lt_top _).ne
  let c₀:=d*(2:ℝ)^(n+1)
  let c₁:=d^2*(2:ℝ)^(n+1)*8
  let c₂:=4+128*d^2
  let c₃:=d*34*(6:ℝ)^n*8/v
  let c₄:=d*(2:ℝ)^(2*(n+1))/v
  let c₅:=d*2*(6:ℝ)^n/v
  let c₆:=d*8*(6:ℝ)^n*8/v
  let C:=1+4*c₀+c₂*c₀+c₂*c₁+c₃+c₄+c₅+c₆
  have hc₀:0≤c₀:=by dsimp [c₀,d];positivity
  have hc₁:0≤c₁:=by dsimp [c₁,d];positivity
  have hc₂:0≤c₂:=by dsimp [c₂];positivity
  have hc₃:0≤c₃:=by dsimp [c₃,d];positivity
  have hc₄:0≤c₄:=by dsimp [c₄,d];positivity
  have hc₅:0≤c₅:=by dsimp [c₅,d];positivity
  have hc₆:0≤c₆:=by dsimp [c₆,d];positivity
  have hC:0<C:=by dsimp [C];positivity
  have hC₀:4*c₀≤C:=by dsimp [C];linarith only [hc₃,hc₄,hc₅,hc₆,mul_nonneg hc₂ hc₀,mul_nonneg hc₂ hc₁]
  have hC₁:c₂*c₀≤C:=by dsimp [C];linarith only [hc₀,hc₃,hc₄,hc₅,hc₆,mul_nonneg hc₂ hc₁]
  have hC₂:c₂*c₁≤C:=by dsimp [C];linarith only [hc₀,hc₃,hc₄,hc₅,hc₆,mul_nonneg hc₂ hc₀]
  have hC₃:c₃≤C:=by dsimp [C];linarith only [hc₀,hc₄,hc₅,hc₆,mul_nonneg hc₂ hc₀,mul_nonneg hc₂ hc₁]
  have hC₄:c₄≤C:=by dsimp [C];linarith only [hc₀,hc₃,hc₅,hc₆,mul_nonneg hc₂ hc₀,mul_nonneg hc₂ hc₁]
  have hC₅:c₅≤C:=by dsimp [C];linarith only [hc₀,hc₃,hc₄,hc₆,mul_nonneg hc₂ hc₀,mul_nonneg hc₂ hc₁]
  have hC₆:c₆≤C:=by dsimp [C];linarith only [hc₀,hc₃,hc₄,hc₅,mul_nonneg hc₂ hc₀,mul_nonneg hc₂ hc₁]
  refine ⟨C,hC,?_⟩
  intro x hx Y hY R r ε κ L hR hr hε hε1 hκ hSmall hL hL' hSupport μ _ hμ hGrowth A B
  obtain ⟨Z,hZ,hS,h₀,h₁,hE,hSup,hRet⟩:=projectorVariable_vector_ball_smoothing hx hY hR hr hε hε1 hκ hSmall hL hL' hSupport hμ hGrowth
  have hYi:Integrable (fun q=>‖radialTangentField Y q‖^2) (sphereVolume n):=(projectorVariable_radialValue_memLp hY).integrable_norm_pow (by decide)
  have hYj:Integrable (fun q=>‖oneFormJetRep Y q‖^2) (sphereVolume n):=(memLp_oneFormJetRep hY).integrable_norm_pow (by decide)
  have hSph:∀ᵐ q∂sphereVolume n,q∈unitSphere n:=ae_restrict_mem (μ:=(μHE[n+1]:Measure (LocalAmbient n))) (isCompact_unitSphere n).measurableSet
  letI:IsFiniteMeasure (sphereVolume n):=finite_sphereVolume n
  have hZi:Integrable (fun q=>‖Z q‖^2) (sphereVolume n):=projectorVariable_integrable_sphere_supported hZ.continuous.continuousOn hSph
  have hZd:Integrable (fun q=>‖fderiv ℝ Z q‖^2) (sphereVolume n):=
    projectorVariable_integrable_sphere_supported (hZ.continuous_fderiv (by simp)).continuousOn hSph
  have hEr:Integrable (fun q=>‖Z q-radialTangentField Y q‖^2) μ:=
    projectorVariable_integrable_sphere_supported (hZ.continuous.continuousOn.sub (projectorVariable_radial_continuousOn_sphere hY)) hμ
  have hRetI:Integrable (fun q=>‖Z q‖^2) μ:=projectorVariable_integrable_sphere_supported hZ.continuous.continuousOn hμ
  have hA:0≤A:=integral_nonneg fun _=>sq_nonneg _
  have hB:0≤B:=integral_nonneg fun _=>sq_nonneg _
  have hAe:ENNReal.ofReal A=∫⁻ q,ENNReal.ofReal (‖radialTangentField Y q‖^2)∂sphereVolume n:=
    ofReal_integral_eq_lintegral_ofReal hYi (Eventually.of_forall fun _=>sq_nonneg _)
  have hBe:ENNReal.ofReal B=∫⁻ q,ENNReal.ofReal (‖oneFormJetRep Y q‖^2)∂sphereVolume n:=
    ofReal_integral_eq_lintegral_ofReal hYj (Eventually.of_forall fun _=>sq_nonneg _)
  -- The real inequalities follow from the genuine nonnegative integral bounds;
  -- no equality is asserted for a nonintegrable expression.
  have hcD:ENNReal.ofReal d=(n+2:ℝ≥0∞):=by dsimp [d];rw [ENNReal.ofReal_add (by positivity) (by norm_num),ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat]
  have hcPow:ENNReal.ofReal ((2:ℝ)^(n+1))=(2:ℝ≥0∞)^(n+1):=by rw [ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
  have h₀r:(∫ q,‖Z q‖^2∂sphereVolume n)≤c₀*A:=by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤c₀*A)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hZi (Eventually.of_forall fun _=>sq_nonneg _),
      ENNReal.ofReal_mul hc₀,hAe,show ENNReal.ofReal c₀=(n+2:ℝ≥0∞)*2^(n+1) from by
        dsimp [c₀];rw [ENNReal.ofReal_mul (by positivity),hcD,hcPow]]
    exact h₀
  have h₁r:(∫ q,‖fderiv ℝ Z q‖^2∂sphereVolume n)≤c₁*B:=by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤c₁*B)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hZd (Eventually.of_forall fun _=>sq_nonneg _),
      ENNReal.ofReal_mul hc₁,hBe,show ENNReal.ofReal c₁=(n+2:ℝ≥0∞)^2*2^(n+1)*8 from by
        dsimp [c₁];rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),hcD,hcPow,ENNReal.ofReal_ofNat]]
    exact h₁
  have hRad:(∫ q,‖radialTangentField Z q‖^2∂sphereVolume n)≤4*c₀*A:=by
    calc
      _≤∫ q,4*‖Z q‖^2∂sphereVolume n:=integral_mono_ae
        ((projectorVariable_radialValue_memLp hZ).integrable_norm_pow (by decide)) (hZi.const_mul _)
        (hSph.mono fun _ hq=>(projectorVariable_ambient_vectorJet hZ hq).1)
      _≤_:=by rw [integral_const_mul,mul_assoc];exact mul_le_mul_of_nonneg_left h₀r (by norm_num)
  have hJet:(∫ q,‖oneFormJetRep Z q‖^2∂sphereVolume n)≤c₂*(c₀*A+c₁*B):=by
    calc
      _≤∫ q,c₂*(‖Z q‖^2+‖fderiv ℝ Z q‖^2)∂sphereVolume n:=integral_mono_ae
        ((memLp_oneFormJetRep hZ).integrable_norm_pow (by decide)) ((hZi.add hZd).const_mul _)
        (hSph.mono fun _ hq=>(projectorVariable_ambient_vectorJet hZ hq).2)
      _≤_:=by rw [integral_const_mul,integral_add hZi hZd];exact mul_le_mul_of_nonneg_left (add_le_add h₀r h₁r) hc₂
  refine ⟨Z,hZ,hS,hRad.trans (mul_le_mul_of_nonneg_right hC₀ hA),hJet.trans ?_,?_,?_,?_⟩
  · calc
      _= (c₂*c₀)*A+(c₂*c₁)*B:=by ring
      _≤ C*A+C*B:=add_le_add (mul_le_mul_of_nonneg_right hC₁ hA) (mul_le_mul_of_nonneg_right hC₂ hB)
      _=_:=by ring
  · have hh:(∫ q in closedBall x L,‖Z q-radialTangentField Y q‖^2∂μ)≤c₃*ε*κ*r*B:=by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤c₃*ε*κ*r*B)).mp
      rw [ofReal_integral_eq_lintegral_ofReal hEr.integrableOn (Eventually.of_forall fun _=>sq_nonneg _)]
      have he:ENNReal.ofReal (c₃*ε*κ*r*B)=(n+2:ℝ≥0∞)*ENNReal.ofReal (34*ε*(κ*6^n*r)/v)*8*ENNReal.ofReal B:=by
        rw [show c₃*ε*κ*r*B=d*(34*ε*(κ*6^n*r)/v)*8*B by dsimp [c₃];ring]
        rw [ENNReal.ofReal_mul (by positivity : 0≤d*(34*ε*(κ*6^n*r)/v)*8),
          ENNReal.ofReal_mul (by positivity : 0≤d*(34*ε*(κ*6^n*r)/v)),
          ENNReal.ofReal_mul (by dsimp [d];positivity),hcD,ENNReal.ofReal_ofNat]
      rw [he,hBe]
      exact hE
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₃ hε.le) hκ) hr.le) hB)
  · intro q
    have hh:(ε*r)^(n+1)*‖Z q‖^2≤c₄*A:=by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤c₄*A)).mp
      rw [ENNReal.ofReal_mul hc₄,hAe,show ENNReal.ofReal c₄=(n+2:ℝ≥0∞)*ENNReal.ofReal ((2:ℝ)^(2*(n+1))/v) from by
        rw [show c₄=d*((2:ℝ)^(2*(n+1))/v) by dsimp [c₄];ring,ENNReal.ofReal_mul (by dsimp [d];positivity),hcD]]
      exact hSup q
    exact hh.trans (mul_le_mul_of_nonneg_right hC₄ hA)
  · have hh:(∫ q in closedBall x L,‖Z q‖^2∂μ)≤κ*(c₅*A/r+c₆*r*B):=by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤κ*(c₅*A/r+c₆*r*B))).mp
      rw [ofReal_integral_eq_lintegral_ofReal hRetI.integrableOn (Eventually.of_forall fun _=>sq_nonneg _)]
      have he:κ*(c₅*A/r+c₆*r*B)=d*((2*(κ*6^n)/(v*r))*A+(8*(κ*6^n)*r/v)*8*B):=by
        dsimp [c₅,c₆];field_simp [hr.ne',hv.ne'] <;> ring
      rw [he,ENNReal.ofReal_mul (by dsimp [d];positivity),hcD,ENNReal.ofReal_add (by positivity) (by positivity)]
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity : 0≤8*(κ*6^n)*r/v),ENNReal.ofReal_ofNat,hAe,hBe]
      exact hRet
    rw [show C*κ*(A/r+r*B)=κ*(C*(A/r+r*B)) by ring]
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ hκ)
    rw [mul_add]
    apply add_le_add
    · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hC₅ (div_nonneg hA hr.le)
    · rw [mul_assoc];exact mul_le_mul_of_nonneg_right hC₆ (mul_nonneg hr.le hB)

end YauGap.Rotation
