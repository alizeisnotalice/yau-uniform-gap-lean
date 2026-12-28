module
public import YauGap.Sampling.LocalPhysicalDensityNormalize

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic
open Metric Set Filter MeasureTheory
open scoped ENNReal

variable {n : ℕ} {M : Set (E (n+2))}

noncomputable def localOriginalDensity (a : ℝ≥0∞) (M : Set (E (n+2))) (σ : ℝ) (p : E (n+2)) (r : ℝ) : ℝ :=
  (a•surfaceMeasure M).real (ball p r)/(σ*r^(n-1))

/-- Original manuscript radius is the inner cap radius. The true
normalized trace density differs from its δ by exactly 4^(n−1). -/
theorem localOriginalDensity_eq_cap (hM : Hypersurface M) (a : ℝ≥0∞) {σ R : ℝ}
    (hσ : 0<σ) (hR : 0<R) (p : E (n+2)) :
    localOriginalDensity a M σ p (R/4)=
      4^(n-1)*(localNormalizedTrace (ENNReal.ofReal σ⁻¹ • (a•surfaceMeasure M)) p R univ).toReal := by
  let ρ:=ENNReal.ofReal σ⁻¹ • (a•surfaceMeasure M)
  have hρ := Measure.ae_smul_measure (actualSurface_supported_sphere hM a) (ENNReal.ofReal σ⁻¹)
  rw [localNormalizedTrace_real_mass ρ hρ p hR]
  have he : ρ.real (ball p (R/4))=σ⁻¹*(a•surfaceMeasure M).real (ball p (R/4)) := by
    unfold ρ
    rw [measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hσ.le)]
    rfl
  rw [he,localOriginalDensity,div_pow]
  field_simp [(pow_pos hR (n-1)).ne',hσ.ne'] <;> ring

/-- Exact improved area growth of the paper, undoing the fixed choice
of rescaled radius r=c0*d. The constant depends only on c0 and n. -/
theorem localPhysical_improved_area (hM : Hypersurface M) (hn : 0<n)
    (a : ℝ≥0∞) (ha : a≠⊤) {σ τ d s : ℝ}
    (hσ : 0<σ) (hτ : 0<τ) (hd : 0<d) (hr1 : τ*d/4≤1)
    (p y : E (n+2)) (hy : ‖y‖=1) (hNear : dist y p≤τ*d/8)
    (hs : 0<s) (hsSmall : s≤τ*d/8) :
    (a•surfaceMeasure M).real (ball y s)≤
      (4*Real.exp ((n:ℝ)/4)*2^n/τ)*localOriginalDensity a M σ p (τ*d/4)*(σ/d)*s^n := by
  have h := localPositive_improved_area_growth hM hn a ha p y hy hσ
    (show 0<τ*d/4 by positivity) hr1
    (show dist y p≤(τ*d/4)/2 by linarith) hs (show s≤(τ*d/4)/2 by linarith)
  refine h.trans_eq ?_
  unfold localOriginalDensity
  field_simp [hτ.ne',hd.ne',hσ.ne'] <;> ring

/-- True closed-ball growth at the density-renormalized physical scale,
needed by the radial derivative cancellation. -/
theorem localPhysical_density_normalized_closed_growth (hM : Hypersurface M) (hn : 0<n)
    (a : ℝ≥0∞) (ha : a≠⊤) (p : E (n+2)) {R : ℝ} (hR : 0<R) (hR1 : R≤1)
    (hδ : 0<(localNormalizedTrace (a•surfaceMeasure M) p R univ).toReal) :
    let ρ:=a•surfaceMeasure M
    let δ:=(localNormalizedTrace ρ p R univ).toReal
    let η:=ENNReal.ofReal δ⁻¹ • ρ
    ∀ y:E (n+2),‖y‖=1→dist y p≤R/8→∀ s,0<s→s≤R/16→
      η.real (closedBall y s)≤(Real.exp ((n:ℝ)/4)*16^n/R)*s^n := by
  dsimp only
  let ρ:=a•surfaceMeasure M
  let δ:=(localNormalizedTrace ρ p R univ).toReal
  let η:=ENNReal.ofReal δ⁻¹ • ρ
  let c:=ENNReal.ofReal δ⁻¹*a
  have hc : c≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha
  have hη : η=c•surfaceMeasure M := by dsimp [η,ρ,c];rw [smul_smul]
  let : IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let : IsFiniteMeasure η:=⟨by
    rw [hη]
    change c*surfaceMeasure M univ<⊤
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  intro y hy hNear s hs hsR
  have hSub:closedBall y s⊆ball y (2*s):=fun z hz=>mem_ball.mpr
    ((mem_closedBall.mp hz).trans_lt (by linarith))
  change η.real (closedBall y s)≤_
  refine (measureReal_mono hSub (measure_ne_top _ _)).trans ?_
  have h:=localPhysical_density_normalized_growth hM hn a ha p hR hR1 hδ y hy hNear (2*s)
    (by positivity) (by linarith)
  refine h.trans_eq ?_
  rw [mul_pow,show (16:ℝ)^n=8^n*2^n by rw [←mul_pow];norm_num]
  ring

end YauGap.Sampling
