module

public import YauGap.Sampling.VolumeRadialWeak
public import YauGap.Sampling.VolumeRadialFlux
public import YauGap.Sampling.DensityRadius

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory Metric Set YauGap.Spectral
open scoped ContDiff ENNReal

variable {n : ℕ} {M : Set (E (n + 2))}

private theorem volumeRadialWeight_chord_sq (n : ℕ) {r : ℝ} (hr : 0 < r) :
    volumeRadialWeight n (r ^ 2) = Real.exp ((n : ℝ) * r ^ 2 / 4) / r ^ n := by
  unfold volumeRadialWeight
  have hpow : (r ^ 2) ^ (-(n : ℝ) / 2) = (r ^ n)⁻¹ := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    simp only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * (-(n : ℝ) / 2) = -(n : ℝ) by ring, Real.rpow_neg hr.le, Real.rpow_natCast]
  rw [hpow]
  exact (div_eq_mul_inv _ _).symm

/-- Minimality yields the small-ball growth for every spherical center and
every finite nonnegative scaling of the induced area. -/
theorem volumeMinimal_open_ball_growth (hM : Hypersurface M) (p : E (n + 2)) (hp : ‖p‖ = 1)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) (hR : R ≤ 1) :
    let μ := c • surfaceMeasure M
    μ.real (ball p r) ≤ Real.exp ((n : ℝ) / 4) * (r / R) ^ n * μ.real (ball p R) := by
  let μ := c • surfaceMeasure M
  let q := volumeSquaredChord p
  let ν := μ.map q
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  let : IsFiniteMeasure μ := ⟨by
    change c * surfaceMeasure M univ < ⊤
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  let : IsFiniteMeasure ν := μ.isFiniteMeasure_map q
  have hq := (contDiff_volumeSquaredChord p).continuous.measurable
  have hF (t : ℝ) : radialCumulative ν t = μ.real {x | q x < t} := by
    rw [radialCumulative, measureReal_def, Measure.map_apply hq measurableSet_Iio]
    rfl
  have h_weak : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → (∀ t, 0 ≤ f t) → (∀ t, 2 ≤ t → f t = 0) →
      (∫ t in Ioc (0 : ℝ) 2, f t * ((n : ℝ) * (2 - t)) * radialCumulative ν t) ≤
        ∫ t, f t * (4 * t) ∂ν := by
    intro f hf hn hs
    simp_rw [hF]
    have h_int : Measurable (fun t : ℝ => f t * (4 * t)) :=
      hf.continuous.measurable.mul (by fun_prop)
    change _ ≤ ∫ t, f t * (4 * t) ∂μ.map (volumeSquaredChord p)
    rw [integral_map hq.aemeasurable h_int.aestronglyMeasurable]
    exact integral_minimal_radial_weak hM p hp c hc f hf hn hs
  have hBall (s : ℝ) (hs : 0 < s) : radialCumulative ν (s ^ 2) = μ.real (ball p s) := by
    rw [hF]
    congr 1
    ext x
    change ‖x - p‖ ^ 2 < s ^ 2 ↔ dist x p < s
    rw [dist_eq_norm]
    exact sq_lt_sq₀ (norm_nonneg _) hs.le
  have hRp : 0 < R := hr.trans_le hrR
  have h_sq := pow_le_pow_left₀ hr.le hrR 2
  have h_Rsq : R ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hRp.le hR 2
  have h_mono := volumeRadial_monotone_of_weak ν n h_weak
    (show r ^ 2 ∈ Ioc (0 : ℝ) 2 from ⟨by positivity, h_sq.trans (h_Rsq.trans (by norm_num))⟩)
    (show R ^ 2 ∈ Ioc (0 : ℝ) 2 from ⟨by positivity, h_Rsq.trans (by norm_num)⟩) h_sq
  change volumeRadialWeight n (r ^ 2) * radialCumulative ν (r ^ 2) ≤
    volumeRadialWeight n (R ^ 2) * radialCumulative ν (R ^ 2) at h_mono
  rw [volumeRadialWeight_chord_sq n hr, volumeRadialWeight_chord_sq n hRp,
    hBall r hr, hBall R hRp] at h_mono
  have h_exp₁ : 1 ≤ Real.exp ((n : ℝ) * r ^ 2 / 4) := Real.one_le_exp_iff.2 (by positivity)
  have h_exp₂ : Real.exp ((n : ℝ) * R ^ 2 / 4) ≤ Real.exp ((n : ℝ) / 4) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left h_Rsq (Nat.cast_nonneg (α := ℝ) n)]
  have h_div : μ.real (ball p r) / r ^ n ≤
      Real.exp ((n : ℝ) / 4) * μ.real (ball p R) / R ^ n := by
    calc
      _ ≤ Real.exp ((n : ℝ) * r ^ 2 / 4) / r ^ n * μ.real (ball p r) := by
        have h := mul_le_mul_of_nonneg_right h_exp₁
          (div_nonneg (measureReal_nonneg (μ := μ) (s := ball p r)) (by positivity : 0 ≤ r ^ n))
        convert h using 1 <;> ring
      _ ≤ Real.exp ((n : ℝ) * R ^ 2 / 4) / R ^ n * μ.real (ball p R) := h_mono
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right h_exp₂
          (div_nonneg (measureReal_nonneg (μ := μ) (s := ball p R)) (by positivity : 0 ≤ R ^ n))
        convert h using 1 <;> ring
  have h := (div_le_iff₀ (pow_pos hr n)).1 h_div
  convert h using 1
  rw [div_pow]
  ring

/-- Comparing with a fixed unit chord radius gives the uniform upper
growth used for normalized minimal area. -/
theorem volumeMinimal_open_ball_upper_growth (hM : Hypersurface M) (p : E (n + 2)) (hp : ‖p‖ = 1)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    let μ := c • surfaceMeasure M
    μ.real (ball p r) ≤ Real.exp ((n : ℝ) / 4) * r ^ n * μ.real univ := by
  let μ := c • surfaceMeasure M
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  let : IsFiniteMeasure μ := ⟨by
    change c * surfaceMeasure M univ < ⊤
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  have h := volumeMinimal_open_ball_growth hM p hp c hc hr hr₁ (le_refl (1 : ℝ))
  simp only [div_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _) :
    μ.real (ball p 1) ≤ μ.real univ) (by positivity))

/-- The spherical form of induced area is the comap of ambient induced
area under the sphere inclusion. -/
noncomputable def volumeSphereTraceMeasure (M : Set (E (n + 2))) (c : ℝ≥0∞) :
    Measure (sphere (0 : E (n + 2)) 1) :=
  (c • surfaceMeasure M).comap Subtype.val

theorem map_volumeSphereTraceMeasure (hM : Hypersurface M) (c : ℝ≥0∞) :
    (volumeSphereTraceMeasure M c).map Subtype.val = c • surfaceMeasure M := by
  let S := sphere (0 : E (n + 2)) 1
  have hS : MeasurableSet S := isClosed_sphere.measurableSet
  have h_emb : MeasurableEmbedding (Subtype.val : S → E (n + 2)) :=
    MeasurableEmbedding.subtypeVal hS
  have h_subset : M ⊆ S := fun x hx => by
    simpa only [S, mem_sphere, dist_zero_right] using hM.2.2.1 x hx
  rw [volumeSphereTraceMeasure, h_emb.map_comap, Subtype.range_coe]
  unfold surfaceMeasure
  rw [Measure.restrict_smul, Measure.restrict_restrict hS, inter_eq_right.mpr h_subset]

theorem volumeSphereTraceMeasure_isFinite (hM : Hypersurface M) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    IsFiniteMeasure (volumeSphereTraceMeasure M c) := by
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have h_univ : volumeSphereTraceMeasure M c univ = c * surfaceMeasure M univ := by
    calc
      _ = volumeSphereTraceMeasure M c (Subtype.val ⁻¹' univ) := by rw [preimage_univ]
      _ = _ := by
        rw [← Measure.map_apply measurable_subtypeVal MeasurableSet.univ, map_volumeSphereTraceMeasure hM c]
        rfl
  exact ⟨by rw [h_univ]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩

theorem volumeSphereTraceMeasure_ae_on_surface (hM : Hypersurface M) (c : ℝ≥0∞) :
    ∀ᵐ x ∂volumeSphereTraceMeasure M c, x.1 ∈ M := by
  have h_mem : ∀ᵐ x ∂surfaceMeasure M, x ∈ M := ae_restrict_mem hM.1.measurableSet
  have h_emb := MeasurableEmbedding.subtypeVal
    (isClosed_sphere.measurableSet : MeasurableSet (sphere (0 : E (n + 2)) 1))
  apply h_emb.ae_map_iff.mp
  rw [map_volumeSphereTraceMeasure hM c]
  exact Measure.ae_smul_measure h_mem c

/-- The closed-ball growth hypothesis used in the density-radius and
weighted-volume arguments holds for the actual minimal hypersurface. -/
theorem radialMassGrowth_volumeSphereTraceMeasure (hM : Hypersurface M)
    (c : ℝ≥0∞) (hc : c ≠ ⊤) {d₀ : ℝ} (hd₀ : d₀ ≤ 1) :
    RadialMassGrowth (volumeSphereTraceMeasure M c) n d₀ (Real.exp ((n : ℝ) / 4) * 2 ^ n) := by
  let S := sphere (0 : E (n + 2)) 1
  let μ := c • surfaceMeasure M
  let μS := volumeSphereTraceMeasure M c
  have h_emb : MeasurableEmbedding (Subtype.val : S → E (n + 2)) :=
    MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet
  have h_map : μS.map Subtype.val = μ := map_volumeSphereTraceMeasure hM c
  let : IsFiniteMeasure μS := volumeSphereTraceMeasure_isFinite hM hc
  apply radialMassGrowth_of_open_ball_growth μS (Real.one_le_exp_iff.2 (by positivity))
  intro x r R hr hrR hRd
  have h_ball (s : ℝ) : μS.real (ball x s) = μ.real (ball x.1 s) := by
    rw [← h_map, measureReal_def, measureReal_def, h_emb.map_apply]
    rfl
  rw [h_ball r, h_ball R]
  exact volumeMinimal_open_ball_growth hM x.1
    (by simpa only [mem_sphere, dist_zero_right] using x.2) c hc hr hrR (hRd.trans hd₀)

end YauGap.Sampling
