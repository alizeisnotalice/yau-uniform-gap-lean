module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace YauGap.Spectral


/-- The normal resolvent multiplier at log scale (t), so (r=e^t). -/
noncomputable def logResolvent (ν t : ℝ) : ℝ := Real.exp t / (Real.exp t + ν)

/-- The literal spectral multiplier satisfies \(\partial_{\log r}P=RP\). -/
theorem hasDerivAt_logResolvent {ν : ℝ} (hν : 0 ≤ ν) (t : ℝ) :
    HasDerivAt (logResolvent ν) ((1 - logResolvent ν t) * logResolvent ν t) t := by
  have hd : 0 < Real.exp t + ν := add_pos_of_pos_of_nonneg (Real.exp_pos t) hν
  have hderiv : HasDerivAt (logResolvent ν)
      ((Real.exp t * (Real.exp t + ν) - Real.exp t * Real.exp t) / (Real.exp t + ν)^2) t :=
    (Real.hasDerivAt_exp t).div ((Real.hasDerivAt_exp t).add_const ν) hd.ne'
  convert hderiv using 1
  unfold logResolvent
  field_simp [hd.ne']


/-- Differentiate a symmetric continuous quadratic form along an actual
normed-space path, such as a resolvent path on the form domain. -/
theorem hasDerivAt_quadratic_path {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : H →L[ℝ] H →L[ℝ] ℝ) (hSymm : ∀ u v, B u v = B v u)
    {u : ℝ → H} {u' : H} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => B (u s) (u s)) (2 * B (u t) u') t := by
  have hb : HasDerivAt (fun s => B (u s)) (B u') t :=
    B.hasFDerivAt.comp_hasDerivAt t hu
  convert hb.clm_apply hu using 1
  rw [hSymm u' (u t)]
  ring

/-- A bounded, nonnegative primitive on the full logarithmic scale controls
the integral of a nonnegative defect bounded by half its derivative. -/
theorem integrable_log_defect_bound (F F' E : ℝ → ℝ) (C : ℝ)
    (hD : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F') (hE : Continuous E)
    (hE₀ : ∀ t, 0 ≤ E t) (hF₀ : ∀ t, 0 ≤ F t) (hFC : ∀ t, F t ≤ C)
    (hDE : ∀ t, 2 * E t ≤ F' t) :
    Integrable E ∧ (∫ t, E t) ≤ C / 2 := by
  have hbound (a b : ℝ) (hab : a ≤ b) : (∫ t in a..b, E t) ≤ C / 2 := by
    have h2E : Continuous (fun t => 2 * E t) := continuous_const.mul hE
    have hI := intervalIntegral.integral_mono_on hab (h2E.intervalIntegrable (μ := volume) a b)
      (hF'.intervalIntegrable (μ := volume) a b) (fun x _ => hDE x)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hD x)
        (hF'.intervalIntegrable a b)] at hI
    linarith [hFC b, hF₀ a]
  have hneg : Tendsto (fun r : ℝ => -r) atTop atBot := tendsto_neg_atTop_atBot
  have hpos : Tendsto (fun r : ℝ => r) atTop atTop := tendsto_id
  have hevent : ∀ᶠ r : ℝ in atTop, (∫ t in (-r)..r, E t) ≤ C / 2 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact hbound (-r) r (by linarith)
  have hint : Integrable E := by
    refine integrable_of_intervalIntegral_norm_bounded (C / 2)
      (fun r => (hE.intervalIntegrable (-r) r).1) hneg hpos ?_
    simpa only [Real.norm_eq_abs, funext (fun t => abs_of_nonneg (hE₀ t))] using hevent
  exact ⟨hint, le_of_tendsto (intervalIntegral_tendsto_integral hint hneg hpos) hevent⟩

/-- The logarithmic-coordinate estimate expressed in the scale measure (dr/r). -/
theorem scale_defect_bound (E : ℝ → ℝ) (C : ℝ)
    (h : (∫ t, E (Real.exp t)) ≤ C / 2) :
    (∫ r in Ioi (0 : ℝ), r⁻¹ * E r) ≤ C / 2 := by
  have hchange := integral_comp_exp (fun r => r⁻¹ * E r)
  simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _), one_mul] at hchange
  exact hchange.ge.trans h


/-- Inversion about a positive normal frequency preserves logarithmic scale
measure. Neither integrability nor a preferred positive frequency is needed
for the Bochner integral identity. -/
theorem positive_frequency_integral {ν : ℝ} (hν : 0 < ν) (K : ℝ → ℝ) :
    (∫ r in Ioi (0 : ℝ), r⁻¹ * K (ν / r)) = (∫ z in Ioi (0 : ℝ), z⁻¹ * K z) := by
  let f : ℝ → ℝ := fun r => ν / r
  have hImage : f '' Ioi (0 : ℝ) = Ioi 0 := by
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact div_pos hν hr
    · intro hz
      have hz' : 0 < z := hz
      refine ⟨ν / z, div_pos hν hz', ?_⟩
      dsimp [f]
      field_simp [hν.ne', hz'.ne']
  have hInj : Set.InjOn f (Ioi (0 : ℝ)) := by
    intro x hx y hy hh
    have hx' : 0 < x := hx
    have hy' : 0 < y := hy
    have he : ν * y = ν * x := (div_eq_div_iff hx'.ne' hy'.ne').mp hh
    exact (mul_left_cancel₀ hν.ne' he).symm
  have hDeriv (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt f (-(ν / r^2)) (Ioi (0 : ℝ)) r := by
    have hr' : 0 < r := hr
    have hderiv : HasDerivAt f ((0 * r - ν * 1) / r^2) r :=
      (hasDerivAt_const r ν).div (hasDerivAt_id r) hr'.ne'
    apply HasDerivAt.hasDerivWithinAt
    simpa only [zero_mul, mul_one, zero_sub, neg_div] using hderiv
  calc
    (∫ r in Ioi (0 : ℝ), r⁻¹ * K (ν / r)) =
        ∫ r in Ioi (0 : ℝ), |-(ν / r^2)| • ((f r)⁻¹ * K (f r)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hr' : 0 < r := hr
      change r⁻¹ * K (ν / r) = |-(ν / r^2)| • ((f r)⁻¹ * K (f r))
      rw [abs_neg, abs_of_pos (div_pos hν (pow_pos hr' 2)), smul_eq_mul, ← mul_assoc]
      congr 1
      dsimp [f]
      field_simp [hν.ne', hr'.ne']
    _ = _ := by
      have hc := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hDeriv hInj
        (fun z : ℝ => z⁻¹ * K z)
      rw [hImage] at hc
      exact hc.symm


/-- The mixed resolvent defect is integrable on the full logarithmic scale.
The path hypothesis is the vector derivative supplied by spectral calculus;
the bound follows from the quadratic form, its cross term, and exhaustion. -/
theorem integrated_mixed_resolvent_defect
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : H →L[ℝ] H →L[ℝ] ℝ) (hSymm : ∀ u v, B u v = B v u)
    (hB : ∀ u, 0 ≤ B u u) (P R : ℝ → H →L[ℝ] H)
    (hSplit : ∀ t u, P t u + R t u = u)
    (hCross : ∀ t u, 0 ≤ B (P t u) (R t u)) (v : H)
    (hPath : ∀ t, HasDerivAt (fun s => P s v) (R t (P t v)) t)
    (hContinuous : Continuous (fun t => R t (P t v))) :
    Integrable (fun t => B (R t (P t v)) (R t (P t v))) ∧
      (∫ t, B (R t (P t v)) (R t (P t v))) ≤ B v v / 2 := by
  let F : ℝ → ℝ := fun t => B (P t v) (P t v)
  let D : ℝ → ℝ := fun t => 2 * B (P t v) (R t (P t v))
  let E : ℝ → ℝ := fun t => B (R t (P t v)) (R t (P t v))
  have hP : Continuous (fun t => P t v) :=
    continuous_iff_continuousAt.mpr (fun t => (hPath t).continuousAt)
  have hD : Continuous D :=
    continuous_const.mul ((B.continuous.comp hP).clm_apply hContinuous)
  have hE : Continuous E := (B.continuous.comp hContinuous).clm_apply hContinuous
  refine integrable_log_defect_bound F D E (B v v)
    (fun t => hasDerivAt_quadratic_path B hSymm (hPath t)) hD hE
    (fun t => hB (R t (P t v))) (fun t => hB (P t v)) ?_ ?_
  · intro t
    have heq : B v v = B (P t v) (P t v) + B (R t v) (R t v) +
        2 * B (P t v) (R t v) := by
      calc
        B v v = B (P t v + R t v) (P t v + R t v) :=
          congrArg (fun x => B x x) (hSplit t v).symm
        _ = _ := by
          simp only [map_add]
          change B (P t v) (P t v) + B (R t v) (P t v) +
            (B (P t v) (R t v) + B (R t v) (R t v)) = _
          rw [hSymm (R t v) (P t v)]
          ring
    dsimp [F]
    linarith [hB (R t v), hCross t v]
  · intro t
    have heq : B (P t v) (R t (P t v)) =
        B (P t (P t v)) (R t (P t v)) + B (R t (P t v)) (R t (P t v)) := by
      calc
        _ = B (P t (P t v) + R t (P t v)) (R t (P t v)) :=
          congrArg (fun x => B x (R t (P t v))) (hSplit t (P t v)).symm
        _ = _ := by rw [map_add]; rfl
    dsimp [E, D]
    linarith [hCross t (P t v)]

end YauGap.Spectral
