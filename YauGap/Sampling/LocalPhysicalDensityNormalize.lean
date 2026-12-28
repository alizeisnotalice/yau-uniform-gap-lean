module
public import YauGap.Sampling.LocalPhysicalPositiveValues
public import YauGap.Sampling.LocalPhysicalChargeScale

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic
open Metric Set Filter MeasureTheory
open scoped ENNReal

variable {n : ℕ} {M : Set (E (n+2))}

/-- Exact conversion of the ENNReal normalized trace mass into the
paper's real weighted open-ball density ratio. -/
theorem localNormalizedTrace_real_mass (ρ : Measure (E (n+2))) (hρ : ∀ᵐ y ∂ρ,y∈unitSphere n)
    (p : E (n+2)) {R : ℝ} (hR : 0<R) :
    (localNormalizedTrace ρ p R univ).toReal=ρ.real (ball p (R/4))/R^(n-1) := by
  rw [localNormalizedTrace_mass ρ hρ,ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hR.le _))]
  rw [measureReal_def]
  ring

/-- Dimension-only upper bound for the actual inner-sheet density,
using the original density-radius comparison, with the exact fixed
cap-radius normalization. -/
theorem localPhysical_density_normalizer_upper (hM : Hypersurface M) (hn : 0<n)
    (a : ℝ≥0∞) (ha : a≠⊤) {σ d₀ : ℝ} (hσ : 0<σ) (hd₀ : 0<d₀) (hd₁ : d₀≤1)
    (p : sphere (0:E (n+2)) 1) {R : ℝ} (hR : 0<R)
    (hRsmall : 16*R≤densityRadius (volumeSphereTraceMeasure M a) n σ d₀ p) :
    let ρ:=ENNReal.ofReal σ⁻¹ • (a•surfaceMeasure M)
    (localNormalizedTrace ρ p.val R univ).toReal≤2*Real.exp ((n:ℝ)/4)*2^n*2^n := by
  dsimp only
  let d:=densityRadius (volumeSphereTraceMeasure M a) n σ d₀ p
  let ρ:=ENNReal.ofReal σ⁻¹ • (a•surfaceMeasure M)
  let D:=2*Real.exp ((n:ℝ)/4)*2^n*2^n
  have hρ := Measure.ae_smul_measure (actualSurface_supported_sphere hM a) (ENNReal.ofReal σ⁻¹)
  have hd : 0<d:=(show 0<16*R by positivity).trans_le hRsmall
  obtain ⟨_,hGrowth⟩:=volumeMinimal_densityRadius_basic hM hn a ha hσ hd₀ hd₁
  have hGr := (hGrowth p p (by rw [dist_self];positivity)).2.2 (R/4)
    (by positivity) (by linarith)
  rw [←actualSurface_density_ball_eq hM a p (R/4)] at hGr
  have hMass : ρ.real (ball p.val (R/4))=
      σ⁻¹*(a•surfaceMeasure M).real (ball p.val (R/4)) := by
    unfold ρ
    rw [measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hσ.le)]
    rfl
  rw [localNormalizedTrace_real_mass ρ hρ p.val hR,hMass]
  have hDen : 0<R^(n-1):=pow_pos hR _
  have hGr' : (a•surfaceMeasure M).real (ball p.val (R/4))≤D*(σ/d)*(R/4)^n := by simpa only [D,d,mul_assoc] using hGr
  calc
    _≤σ⁻¹*(D*(σ/d)*(R/4)^n)/R^(n-1) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hGr' (inv_nonneg.mpr hσ.le)) hDen.le
    _=D*(R/d)/(4:ℝ)^n := by
      rw [div_pow,show R^n=R^(n-1)*R by nth_rw 1 [show n=(n-1)+1 by omega];rw [pow_succ]]
      field_simp [hσ.ne',hd.ne',hDen.ne'] <;> ring
    _≤D := by
      have hD : 0≤D:=by dsimp [D];positivity
      have hRd : R/d≤1 := (div_le_one₀ hd).2 (by linarith)
      have h4 : (1:ℝ)≤4^n:=one_le_pow₀ (by norm_num)
      calc
        _≤D*1/4^n := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRd hD) (by positivity)
        _≤D := by rw [mul_one];exact div_le_self hD h4

/-- Density-renormalized physical area growth on the inner cap.
The cancellation/gradient receiver sees the true minimal-surface
measure scaled by exactly δ⁻¹. -/
theorem localPhysical_density_normalized_growth (hM : Hypersurface M) (hn : 0<n)
    (a : ℝ≥0∞) (ha : a≠⊤) (p : E (n+2)) {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (hδ : 0<(localNormalizedTrace (a•surfaceMeasure M) p R univ).toReal) :
    let ρ:=a•surfaceMeasure M
    let δ:=(localNormalizedTrace ρ p R univ).toReal
    let η:=ENNReal.ofReal δ⁻¹ • ρ
    ∀ y:E (n+2),‖y‖=1→dist y p≤R/8→∀ s,0<s→s≤R/8→
      η.real (ball y s)≤(Real.exp ((n:ℝ)/4)*8^n/R)*s^n := by
  dsimp only
  let ρ:=a•surfaceMeasure M
  let δ:=(localNormalizedTrace ρ p R univ).toReal
  let η:=ENNReal.ofReal δ⁻¹ • ρ
  let c:=ENNReal.ofReal δ⁻¹*a
  have hρ:=actualSurface_supported_sphere hM a
  have hc : c≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha
  have hη : η=c•surfaceMeasure M := by dsimp [η,ρ,c];rw [smul_smul]
  let : IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let : IsFiniteMeasure η:=⟨by
    rw [hη]
    change c*surfaceMeasure M univ<⊤
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  have hMass : η.real (ball p (R/4))=R^(n-1) := by
    have hδeq : δ=ρ.real (ball p (R/4))/R^(n-1):=localNormalizedTrace_real_mass ρ hρ p hR
    change (ENNReal.ofReal δ⁻¹ • ρ).real (ball p (R/4))=_
    rw [measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hδ.le)]
    change δ⁻¹*ρ.real (ball p (R/4))=_
    rw [show ρ.real (ball p (R/4))=δ*R^(n-1) from (div_eq_iff (pow_pos hR _).ne').mp hδeq.symm,
      ←mul_assoc,inv_mul_cancel₀ hδ.ne',one_mul]
  intro y hy hNear s hs hsR
  have hSub : ball y (R/8)⊆ball p (R/4) := fun z hz=>mem_ball.mpr
    ((dist_triangle z y p).trans_lt (by linarith [mem_ball.mp hz]))
  have h := volumeMinimal_open_ball_growth hM y hy c hc hs hsR (by linarith : R/8≤1)
  rw [←hη] at h
  change η.real (ball y s)≤_
  calc
    _≤Real.exp ((n:ℝ)/4)*(s/(R/8))^n*η.real (ball y (R/8)) := h
    _≤Real.exp ((n:ℝ)/4)*(s/(R/8))^n*η.real (ball p (R/4)) :=
      mul_le_mul_of_nonneg_left (measureReal_mono hSub (measure_ne_top _ _)) (by positivity)
    _=_ := by
      rw [hMass,show s/(R/8)=8*s/R by ring,div_pow,mul_pow,
        show R^n=R^(n-1)*R by nth_rw 1 [show n=(n-1)+1 by omega];rw [pow_succ]]
      field_simp [hR.ne'] <;> ring

end YauGap.Sampling
