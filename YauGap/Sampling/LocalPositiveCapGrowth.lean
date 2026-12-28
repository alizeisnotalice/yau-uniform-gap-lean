module
public import YauGap.Sampling.LocalSphereCapKernel
public import YauGap.Sampling.VolumeDensityMinimal
public import YauGap.Sampling.LocalConformalSphereMass
public import YauGap.Absorption

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic
open Metric Set Filter MeasureTheory
open scoped ENNReal

variable {n : ℕ} {M : Set (E (n+2))}

theorem actualSurface_supported_sphere (hM : Hypersurface M) (c : ℝ≥0∞) :
    ∀ᵐ y ∂(c•surfaceMeasure M),y∈unitSphere n :=
  Measure.ae_smul_measure ((ae_restrict_mem hM.1.measurableSet).mono
    (fun y hy=>hM.2.2.1 y hy)) c

theorem actualSurface_global_ball_growth (hM : Hypersurface M) (c : ℝ≥0∞) (hc : c≠⊤) :
    let μ:=c•surfaceMeasure M
    ∀ z : E (n+2),∀ s : ℝ,0<s→s≤1/2→
      μ (ball z s)≤ENNReal.ofReal (Real.exp ((n:ℝ)/4)*2^n*μ.real univ*s^n) := by
  let μ:=c•surfaceMeasure M
  let : IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let : IsFiniteMeasure μ:=⟨by change c*surfaceMeasure M univ<⊤;exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  dsimp only
  intro z s hs hs1
  have hOn:=actualSurface_supported_sphere hM c
  have he : μ (ball z s)=μ (ball z s∩unitSphere n) := by
    have hEq:(ball z s:Set (E (n+2)))=ᵐ[μ] ball z s∩unitSphere n :=
      hOn.mono (fun y hy=>by simp [hy])
    exact measure_congr hEq
  by_cases h : (ball z s∩unitSphere n).Nonempty
  · obtain ⟨y,hy⟩:=h
    have hSub : ball z s∩unitSphere n⊆ball y (2*s) := by
      intro w hw
      have ht:=dist_triangle w z y
      rw [dist_comm z y] at ht
      exact mem_ball.mpr (ht.trans_lt (by linarith [mem_ball.mp hw.1,mem_ball.mp hy.1]))
    have hGr:=volumeMinimal_open_ball_upper_growth hM y hy.2 c hc (show 0<2*s by positivity) (by linarith : 2*s≤1)
    rw [he]
    apply (measure_mono hSub).trans
    rw [←ENNReal.ofReal_toReal (measure_ne_top μ (ball y (2*s)))]
    apply ENNReal.ofReal_le_ofReal
    change μ.real (ball y (2*s))≤_
    exact hGr.trans_eq (by rw [mul_pow];ring)
  · rw [he,Set.not_nonempty_iff_eq_empty.mp h,measure_empty]
    exact bot_le

theorem actualSurface_conformal_integrable (hM : Hypersurface M) (hn : 2≤n)
    (c : ℝ≥0∞) (hc : c≠⊤) (x : E (n+2)) :
    Integrable (localConformalGreen n x) (c•surfaceMeasure M) := by
  let μ:=c•surfaceMeasure M
  let : IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let : IsFiniteMeasure μ:=⟨by change c*surfaceMeasure M univ<⊤;exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  let K:=Real.exp ((n:ℝ)/4)*2^n*μ.real univ
  have hK : 0≤K:=by dsimp [K];positivity
  exact localConformalGreen_integrable n n hn (by linarith) μ x (by norm_num : 0<(1/4:ℝ)) hK
    (fun z s hs hss=>actualSurface_global_ball_growth hM c hc z s hs (by linarith))

theorem actualSurface_density_ball_eq (hM : Hypersurface M) (c : ℝ≥0∞)
    (x : sphere (0:E (n+2)) 1) (s : ℝ) :
    (c•surfaceMeasure M).real (ball x.val s)=(volumeSphereTraceMeasure M c).real (ball x s) := by
  rw [←map_volumeSphereTraceMeasure hM c,measureReal_def,Measure.map_apply measurable_subtypeVal measurableSet_ball]
  rfl

/-- Actual restricted physical normalized measure has small-scale row
growth at ALL ambient centers, including centers off the unit sphere.
Its dimension-only constant is independent of the surface. -/
theorem actualSurface_density_cap_growth (hM : Hypersurface M) (hn : 0<n)
    (c : ℝ≥0∞) (hc : c≠⊤) {σ d₀ : ℝ} (hσ : 0<σ) (hd₀ : 0<d₀) (hd₁ : d₀≤1)
    (p : sphere (0:E (n+2)) 1) {R : ℝ} (hR : 0<R)
    (hRsmall : 16*R≤densityRadius (volumeSphereTraceMeasure M c) n σ d₀ p) :
    let d:=densityRadius (volumeSphereTraceMeasure M c) n σ d₀ p
    let η:=(ENNReal.ofReal σ⁻¹ • (c•surfaceMeasure M)).restrict (localSphereCapSet p.val R)
    ∀ z : E (n+2),∀ s : ℝ,0<s→s≤2*R→
      η (ball z s)≤ENNReal.ofReal ((2*Real.exp ((n:ℝ)/4)*2^n*2^n*2^n/d)*s^n) := by
  let d:=densityRadius (volumeSphereTraceMeasure M c) n σ d₀ p
  let μ:=c•surfaceMeasure M
  let D:=localSphereCapSet p.val R
  let η:=(ENNReal.ofReal σ⁻¹ • μ).restrict D
  let : IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let : IsFiniteMeasure μ:=⟨by change c*surfaceMeasure M univ<⊤;exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  have hd : 0<d := (show 0<16*R by positivity).trans_le hRsmall
  obtain ⟨_,hGrowth⟩:=volumeMinimal_densityRadius_basic hM hn c hc hσ hd₀ hd₁
  dsimp only
  intro z s hs hsR
  change (ENNReal.ofReal σ⁻¹ • μ).restrict D (ball z s)≤_
  rw [Measure.restrict_apply measurableSet_ball,Measure.smul_apply]
  by_cases hnempty : (ball z s∩D).Nonempty
  · obtain ⟨y,hy⟩:=hnempty
    let y':sphere (0:E (n+2)) 1:=⟨y,mem_sphere_zero_iff_norm.mpr hy.2.2⟩
    have hNear : dist y' p≤d/4 := by
      change dist y p.val≤d/4
      have h:=mem_ball.mp hy.2.1
      linarith
    have hSub : ball z s∩D⊆ball y (2*s) := by
      intro w hw
      have ht:=dist_triangle w z y
      rw [dist_comm z y] at ht
      exact mem_ball.mpr (ht.trans_lt (by linarith [mem_ball.mp hw.1,mem_ball.mp hy.1]))
    have h2s : 0<2*s:=by positivity
    have h2sSmall : 2*s≤d/4 := by linarith
    have hGr := (hGrowth p y' hNear).2.2 (2*s) h2s h2sSmall
    rw [←actualSurface_density_ball_eq hM c y' (2*s)] at hGr
    change μ.real (ball y (2*s))≤_ at hGr
    calc
      _≤ENNReal.ofReal σ⁻¹*μ (ball y (2*s)) := mul_le_mul_right (measure_mono hSub) _
      _=ENNReal.ofReal (σ⁻¹*μ.real (ball y (2*s))) := by
        rw [←ENNReal.ofReal_toReal (measure_ne_top μ (ball y (2*s))),←ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le)]
        rfl
      _≤ENNReal.ofReal ((2*Real.exp ((n:ℝ)/4)*2^n*2^n*2^n/d)*s^n) := by
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_left hGr (inv_nonneg.mpr hσ.le)).trans_eq ?_
        change σ⁻¹*((2*(Real.exp ((n:ℝ)/4)*2^n)*2^n)*(σ/d)*(2*s)^n)=_
        rw [mul_pow]
        field_simp [hσ.ne',hd.ne'] <;> ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hnempty,measure_empty,smul_zero]
    exact bot_le

end YauGap.Sampling
