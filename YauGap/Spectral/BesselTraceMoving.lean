module

public import YauGap.Spectral.BesselTraceAngular
public import YauGap.Spectral.BesselTraceRadialGrowth
public import YauGap.Spectral.NormalChainCompactness
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace YauGap.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The chord radius used in the Besicovitch exceptional set is exactly
the angular cutoff at one. -/
noncomputable def besselTraceGood (η ξ : Measure (BesselTraceSphere E)) (A : ℝ) :
    Set (BesselTraceSphere E) :=
  (normalChainBadCenters η ξ (ENNReal.ofReal A) (2 * Real.sin (1 / 2)))ᶜ

noncomputable def besselTraceComparison (n : ℕ) (A M : ℝ) : ℝ :=
  (Real.exp A * M / (Real.sin 1)^n) * (Real.pi / 2)^n

/-- At every retained center the true spherical integrating factor is
monotone and controls the chord ball growth. The comparison retains
radial atoms using the underlying half-open Stieltjes identity. -/
theorem bessel_trace_good_growth (η ξ : Measure (BesselTraceSphere E))
    [IsFiniteMeasure η] [IsFiniteMeasure ξ] (n : ℕ) (A M : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hMass : η univ ≤ ENNReal.ofReal M) (x : BesselTraceSphere E)
    (D : BesselTraceRadialDistribution η ξ n x) (hx : x ∈ besselTraceGood η ξ A)
    {r : ℝ} (hr : 0 < r) (hr₀ : r ≤ 2 / Real.pi) :
    η (ball x r) ≤ ENNReal.ofReal (besselTraceComparison n A M * r^n) := by
  let ν := besselTraceRadialPush η x
  let ζ := besselTraceRadialPush ξ x
  have hOneπ : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hMono : MonotoneOn (fun t => Real.exp (A * t) * radialCumulative ν t /
      (Real.sin t)^n) (Ioc (0 : ℝ) 1) := by
    apply spherical_radial_monotone_of_interval_flux ν A 1 n hOneπ
    intro a ha b hb hab
    have hbπ : b ≤ Real.pi / 2 := by linarith [hb.2, Real.pi_gt_three]
    apply bessel_trace_exponential_radial_flux ν ζ n A hA ha.1 hab hbπ
    · exact fun t ht => bessel_trace_good_angular_center η ξ A hA x hx
        (ha.1.trans_le ht.1) (ht.2.le.trans hb.2)
    · exact bessel_trace_radial_distribution_order η ξ n x D ha.1 hbπ
  have hGrowth := radial_growth_of_integrating_factor A 1 n (radialCumulative ν) hA
    zero_lt_one hOneπ (fun _ _ => measureReal_nonneg) hMono
  have hν₁ : radialCumulative ν 1 ≤ M := by
    have hR : ν (Iio 1) ≤ ENNReal.ofReal M :=
      (measure_mono (subset_univ _)).trans (by simpa only [ν, bessel_trace_radial_push_univ] using hMass)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hR).trans_eq (ENNReal.toReal_ofReal hM)
  let t := Real.pi / 2 * r
  have hC : 0 < Real.pi / 2 := by positivity
  have hT₀ : 0 < t := mul_pos hC hr
  have hT₁ : t ≤ 1 := by
    calc
      t ≤ (Real.pi / 2) * (2 / Real.pi) := mul_le_mul_of_nonneg_left hr₀ hC.le
      _ = 1 := by field_simp [Real.pi_pos.ne']
  have hTπ : t ≤ Real.pi := hT₁.trans hOneπ.le
  have hSet : ball x r ⊆ ball x (2 * Real.sin (t / 2)) := by
    rw [← normal_chain_angular_ball_eq_chord_ball x t hT₀.le hTπ]
    intro y hy
    have hx' : ‖(x : E)‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using x.property
    have hy' : ‖(y : E)‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using y.property
    have hBound := (normal_chain_chord_distance_bounds (x : E) (y : E) hx' hy').1
    have hDist : dist (x : E) (y : E) < r := by
      rw [dist_comm]
      exact hy
    have hPart : 2 / Real.pi * besselTraceAngularRadius x y < r := hBound.trans_lt hDist
    have hPrec := mul_lt_mul_of_pos_left hPart hC
    change besselTraceAngularRadius x y < t
    convert hPrec using 1
    rw [← mul_assoc]
    have hCancel : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp [Real.pi_pos.ne']
    rw [hCancel, one_mul]
  have hF : radialCumulative ν t ≤ besselTraceComparison n A M * r^n := by
    apply (hGrowth t ⟨hT₀, hT₁⟩).trans
    simp only [besselTraceComparison, mul_one, t, mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hν₁ (Real.exp_nonneg _)) ?_) (mul_nonneg (pow_nonneg hC.le _) (pow_nonneg hr.le _))
    exact pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) hOneπ.le) _
  calc
    _ ≤ η (ball x (2 * Real.sin (t / 2))) := measure_mono hSet
    _ = ν (Iio t) := (bessel_trace_radial_push_chord η x hT₀.le hTπ).symm
    _ = ENNReal.ofReal (radialCumulative ν t) := (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hF

/-- Minimal-area growth from the zero-divergence radial identity.
At zero relative threshold the exceptional set is empty. -/
theorem bessel_trace_stationary_growth (η : Measure (BesselTraceSphere E)) [IsFiniteMeasure η]
    (n : ℕ) (M : ℝ) (hM : 0 ≤ M) (hMass : η univ ≤ ENNReal.ofReal M)
    (D : ∀ x, BesselTraceRadialDistribution η 0 n x) :
    ∀ x r, 0 < r → r ≤ 2 / Real.pi →
      η (ball x r) ≤ ENNReal.ofReal (besselTraceComparison n 0 M * r^n) := by
  intro x r hr hr₀
  refine bessel_trace_good_growth η 0 n 0 M le_rfl hM hMass x (D x) ?_ hr hr₀
  rintro ⟨s, hs, hs₀, hBad⟩
  simpa using hBad

/-- Good-center growth recentered to a uniform growth bound on all balls
for the actual restricted moving measure. -/
theorem bessel_trace_restricted_growth (η ξ : Measure (BesselTraceSphere E))
    [IsFiniteMeasure η] [IsFiniteMeasure ξ] (n : ℕ) (A M : ℝ)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hMass : η univ ≤ ENNReal.ofReal M)
    (D : ∀ x, BesselTraceRadialDistribution η ξ n x) :
    let K := max (besselTraceComparison n A M * (2 : ℝ)^n) (M * (2 / (2 / Real.pi))^n)
    0 ≤ K ∧ ∀ x r, 0 < r → (η.restrict (besselTraceGood η ξ A)) (ball x r) ≤
      ENNReal.ofReal (K * r^n) := by
  have hCut : 0 < 2 / Real.pi := by positivity
  have hNonneg : 0 ≤ M * (2 / (2 / Real.pi))^n :=
    mul_nonneg hM (pow_nonneg (div_nonneg (by norm_num) hCut.le) _)
  exact ⟨hNonneg.trans (le_max_right _ _), restricted_ball_growth η (besselTraceGood η ξ A)
    (2 / Real.pi) (besselTraceComparison n A M) M hCut hM hMass n
    (fun x hx _ hr hr₀ => bessel_trace_good_growth η ξ n A M hA hM hMass x (D x) hx hr hr₀)⟩

/-- Moving convergence after deriving the exceptional mass and all
restricted growth bounds from the raw radial tensor tests. The trace
input is the ordinary uniform trace bound for arbitrary growth measures. -/
theorem bessel_trace_moving_from_uniform (η ξ : ℕ → Measure (BesselTraceSphere E))
    [∀ i, IsFiniteMeasure (η i)] [∀ i, IsFiniteMeasure (ξ i)]
    (n : ℕ) (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hη : ∀ i, η i univ ≤ ENNReal.ofReal M) (hξ : ∀ i, ξ i univ ≤ ENNReal.ofReal N)
    (D : ∀ i x, BesselTraceRadialDistribution (η i) (ξ i) n x)
    (u : ℕ → BesselTraceSphere E → ℝ) (v : BesselTraceSphere E → ℝ)
    (hu : ∀ i, Measurable (u i)) (hv : Measurable v)
    (e : ℕ → ℝ≥0∞) (he : Tendsto e atTop (𝓝 0)) (T : ℝ≥0∞) (hT : T ≠ ∞)
    (hTrace : ∀ (i : ℕ) (μ : Measure (BesselTraceSphere E)) (K : ℝ),
      0 ≤ K → (∀ x r, 0 < r → r ≤ 1 → μ (ball x r) ≤ ENNReal.ofReal (K * r^n)) →
      (∫⁻ x, ENNReal.ofReal (dist (u i x) (v x)^2) ∂μ) ≤ T * ENNReal.ofReal K * e i) :
    MovingInMeasure η u v := by
  let : HasBesicovitchCovering (BesselTraceSphere E) := normal_chain_chord_sphere_besicovitch
  obtain ⟨L, hL⟩ := normal_chain_relative_bad_center_bound (X := BesselTraceSphere E)
  let G (A : ℝ) (i : ℕ) := besselTraceGood (η i) (ξ i) A
  let loss (A : ℝ) := ENNReal.ofReal (((L : ℝ) * N) / A)
  have hLoss : Tendsto loss atTop (𝓝 0) := by
    have h : Tendsto (fun A : ℝ => ((L : ℝ) * N) / A) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [loss, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h
  let K (A : ℝ) := max (besselTraceComparison n A M * (2 : ℝ)^n) (M * (2 / (2 / Real.pi))^n)
  refine moving_of_trace_bound η u v hu hv G
    (fun A i => (normal_chain_bad_centers_measurable (η i) (ξ i) _ _).compl)
    loss hLoss ?_ e he (fun A => T * ENNReal.ofReal (K A))
    (fun A _ => ENNReal.mul_ne_top hT ENNReal.ofReal_ne_top) ?_
  · intro A hA i
    let Bad := normalChainBadCenters (η i) (ξ i) (ENNReal.ofReal A) (2 * Real.sin (1 / 2))
    have hFin : ((L : ℝ≥0∞) * ENNReal.ofReal N) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top L) ENNReal.ofReal_ne_top
    have hOrd : ENNReal.ofReal A * η i Bad ≤ (L : ℝ≥0∞) * ENNReal.ofReal N :=
      (hL (η i) (ξ i) _ _).trans (mul_le_mul_right (hξ i) _)
    have hOrd' := ENNReal.toReal_mono hFin hOrd
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hA.le,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal hN] at hOrd'
    have hDiv : (η i Bad).toReal ≤ (L : ℝ) * N / A :=
      (le_div_iff₀ hA).mpr (by simpa only [mul_comm A] using hOrd')
    have hSub : η i Bad ≤ loss A := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (η i) _)]
      exact ENNReal.ofReal_le_ofReal hDiv
    simpa only [G, besselTraceGood, compl_compl] using hSub
  · intro A hA i
    have h := bessel_trace_restricted_growth (η i) (ξ i) n A M hA.le hM (hη i) (D i)
    exact hTrace i ((η i).restrict (G A i)) (K A) h.1 (fun x r hr _ => h.2 x r hr)

end YauGap.Spectral
