module

public import YauGap.Frequency.PhysicalFilters
public import YauGap.Normal.Conditional

/-! # Actual normal Markov resolvent, truncated 3/2 moments -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ENNReal

namespace YauGap.Frequency

open YauGap.Normal Resolvent

variable {n : ℕ} {M : Set (E (n+2))}

/-- Truncated scalar moment, not a bound on the total L^{3/2} mass. -/
def tailPower (c x : ℝ) : ℝ := if c< |x| then |x|^(3/2:ℝ) else 0

theorem tailPower_nonneg (c x : ℝ) : 0≤tailPower c x := by
  unfold tailPower
  split <;> positivity

theorem tailPower_le (c x : ℝ) : tailPower c x≤ |x|^(3/2:ℝ) := by
  unfold tailPower
  split
  · exact le_rfl
  · positivity

theorem measurable_tailPower (c : ℝ) : Measurable (tailPower c) := by
  unfold tailPower
  have hAbs : Measurable (fun x:ℝ=>|x|) := by
    simpa only [Real.norm_eq_abs,id_eq] using (measurable_id.norm : Measurable (fun x:ℝ=>‖x‖))
  exact Measurable.ite (measurableSet_lt measurable_const hAbs)
    ((Real.continuous_rpow_const (q:=(3/2:ℝ)) (by norm_num)).measurable.comp hAbs) measurable_const

theorem tailPower_antitone {c d : ℝ} (hcd : c≤d) (x : ℝ) :
    tailPower d x≤tailPower c x := by
  unfold tailPower
  split
  · rw [if_pos (lt_of_le_of_lt hcd ‹d< |x|›)]
  · split <;> positivity

def physicalTailMoment {X : Type*} [MeasurableSpace X] (μ : Measure X) (c : ℝ) (f : X→ℝ) :=
  ∫ x,tailPower c (f x) ∂μ

theorem physicalTailMoment_eq_setIntegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (c : ℝ) {f : X→ℝ} (hf : Measurable f) :
    physicalTailMoment μ c f = ∫ x in {x | c< |f x|}, |f x|^(3/2:ℝ) ∂μ := by
  rw [←integral_indicator (measurableSet_lt measurable_const (show Measurable (fun x=>|f x|) from by simpa only [Real.norm_eq_abs] using hf.norm))]
  rfl

theorem tailPower_integrable_L2 (hM : Hypersurface M) (x : ScalarL2 M) :
    Integrable (fun q=>|x q|^(3/2:ℝ)) (surfaceMeasure M) := by
  letI : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have h : MemLp (x : E (n+2)→ℝ) (ENNReal.ofReal (3/2:ℝ)) (surfaceMeasure M) :=
    (Lp.memLp x).mono_exponent (by norm_num)
  have hh := h.integrable_norm_rpow (by norm_num) (by simp)
  simpa [Real.norm_eq_abs,ENNReal.toReal_ofReal (by norm_num : 0≤(3/2:ℝ))] using hh

theorem tailPower_integrable (hM : Hypersurface M) (x : ScalarL2 M) (c : ℝ) :
    Integrable (fun q=>tailPower c (x q)) (surfaceMeasure M) := by
  apply (tailPower_integrable_L2 hM x).mono'
    ((measurable_tailPower c).comp (Lp.stronglyMeasurable x).measurable).aestronglyMeasurable
  exact ae_of_all _ fun q=>by
    change ‖tailPower c (x q)‖≤_
    rw [Real.norm_eq_abs,abs_of_nonneg (tailPower_nonneg _ _)]; exact tailPower_le _ _

/-- The actual Markov normal resolvent contracts the 3/2 moment, including
all smooth or rough actual surface L² inputs. -/
theorem fullP_threeHalf_moment (hM : Hypersurface M) {t : ℝ} (ht : 0<t)
    (x : ScalarL2 M) :
    (∫ q,|(fullP hM t x) q|^(3/2:ℝ)∂surfaceMeasure M)≤
      ∫ q,|x q|^(3/2:ℝ)∂surfaceMeasure M := by
  let p := ENNReal.ofReal (3/2:ℝ)
  have hp : 1≤p := by dsimp [p]; norm_num
  have h := (fullP_markov hM ht).lp_contract x hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by dsimp [p]; norm_num) (by simp [p])
      (Lp.aestronglyMeasurable _),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by dsimp [p]; norm_num) (by simp [p])
      (Lp.aestronglyMeasurable _)] at h
  have hpR : p.toReal=(3/2:ℝ) := ENNReal.toReal_ofReal (by norm_num)
  rw [hpR] at h
  have hL := ENNReal.rpow_le_rpow h (by norm_num : 0≤(3/2:ℝ))
  rw [←ENNReal.rpow_mul,←ENNReal.rpow_mul,show 1/(3/2:ℝ)*(3/2)=1 by norm_num,
    ENNReal.rpow_one,ENNReal.rpow_one] at hL
  have hEq (y : ScalarL2 M) :
      (∫⁻ q,‖y q‖ₑ^(3/2:ℝ)∂surfaceMeasure M)=
        ENNReal.ofReal (∫ q,|y q|^(3/2:ℝ)∂surfaceMeasure M) := by
    rw [ofReal_integral_eq_lintegral_ofReal (tailPower_integrable_L2 hM y)
      (ae_of_all _ fun _=>Real.rpow_nonneg (abs_nonneg _) _)]
    apply lintegral_congr
    intro q
    rw [←ofReal_norm,Real.norm_eq_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
  rw [hEq (fullP hM t x),hEq x] at hL
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (fun _=>Real.rpow_nonneg (abs_nonneg _) _))).mp hL

/-- The L² high part is the actual indicator of the indicated tail. -/
def highTail (x : ScalarL2 M) (c : ℝ) : ScalarL2 M :=
  let S := {q | c< |x q|}
  let hS : MeasurableSet S := measurableSet_lt measurable_const (show Measurable (fun q=>|x q|) from by simpa only [Real.norm_eq_abs] using (Lp.stronglyMeasurable x).measurable.norm)
  let h := (Lp.memLp x).indicator hS.nullMeasurableSet
  h.toLp (S.indicator (x : E (n+2)→ℝ))

theorem highTail_ae (x : ScalarL2 M) (c : ℝ) :
    (highTail x c : E (n+2)→ℝ)=ᵐ[surfaceMeasure M]
      ({q | c< |x q|} : Set (E (n+2))).indicator (x : E (n+2)→ℝ) := by
  unfold highTail
  exact MemLp.coeFn_toLp _

theorem highTail_moment (x : ScalarL2 M) (c : ℝ) :
    (∫ q,|highTail x c q|^(3/2:ℝ)∂surfaceMeasure M)=
      physicalTailMoment (surfaceMeasure M) c x := by
  unfold physicalTailMoment
  apply integral_congr_ae
  filter_upwards [highTail_ae x c] with q hq
  rw [hq]
  by_cases h : c< |x q|
  · simp [tailPower,h]
  · simp [tailPower,h]

theorem lowTail_abs_bound (x : ScalarL2 M) {c : ℝ} (hc : 0<c) :
    ∀ᵐ q∂surfaceMeasure M, |(x-highTail x c) q|≤c := by
  filter_upwards [highTail_ae x c,Lp.coeFn_sub x (highTail x c)] with q hq he
  rw [he,Pi.sub_apply,hq]
  by_cases h : c< |x q|
  · simp [h,hc.le]
  · simp [h,le_of_not_gt h]

theorem fullP_abs_bound (hM : Hypersurface M) {t : ℝ} (ht : 0<t)
    {x : ScalarL2 M} {c : ℝ} (hc : 0≤c)
    (hx : ∀ᵐ q∂surfaceMeasure M,|x q|≤c) :
    ∀ᵐ q∂surfaceMeasure M,|fullP hM t x q|≤c := by
  have hOne := surfaceL2_ae hM (fun _=>1) continuous_const
  have hup : ∀ᵐ q∂surfaceMeasure M,x q≤(c • surfaceOneL2 hM) q := by
    filter_upwards [hx,hOne,Lp.coeFn_smul c (surfaceOneL2 hM)] with q hq h1 hs
    change surfaceOneL2 hM q=1 at h1
    rw [hs,Pi.smul_apply,smul_eq_mul,h1,mul_one]
    exact (abs_le.mp hq).2
  have hlo : ∀ᵐ q∂surfaceMeasure M,((-c) • surfaceOneL2 hM) q≤x q := by
    filter_upwards [hx,hOne,Lp.coeFn_smul (-c) (surfaceOneL2 hM)] with q hq h1 hs
    change surfaceOneL2 hM q=1 at h1
    rw [hs,Pi.smul_apply,smul_eq_mul,h1,mul_one]
    exact (abs_le.mp hq).1
  have hU := fullP_mono hM ht hup
  have hL := fullP_mono hM ht hlo
  rw [fullP_constant] at hU hL
  filter_upwards [hU,hL,hOne,Lp.coeFn_smul c (surfaceOneL2 hM),
    Lp.coeFn_smul (-c) (surfaceOneL2 hM)] with q hUq hLq h1 hp hn
  change surfaceOneL2 hM q=1 at h1
  rw [hp,Pi.smul_apply,smul_eq_mul,h1,mul_one] at hUq
  rw [hn,Pi.smul_apply,smul_eq_mul,h1,mul_one] at hLq
  exact abs_le.mpr ⟨hLq,hUq⟩

/-- The exact truncated tail transfer: low input is contracted in sup
norm, high input uses the actual Markov 3/2 contraction. -/
theorem fullP_truncated_moment (hM : Hypersurface M) {t : ℝ} (ht : 0<t)
    (x : ScalarL2 M) {c : ℝ} (hc : 0<c) :
    physicalTailMoment (surfaceMeasure M) c (fullP hM t x) ≤
      (2:ℝ)^(3/2:ℝ)*physicalTailMoment (surfaceMeasure M) (c/2) x := by
  let high := highTail x (c/2)
  let low := x-high
  let P := fullP hM t
  have hLow := fullP_abs_bound hM ht (show 0≤c/2 by positivity)
    (lowTail_abs_bound x (show 0<c/2 by positivity))
  have hx : x = low+high := by dsimp [low]; abel
  have hP : P x=P low+P high := by rw [←map_add,←hx]
  have hAE : ∀ᵐ q∂surfaceMeasure M,tailPower c (P x q)≤(2:ℝ)^(3/2:ℝ)*|(P high) q|^(3/2:ℝ) := by
    filter_upwards [hLow,Lp.coeFn_add (P low) (P high)] with q hl ha
    change |P low q|≤c/2 at hl
    have he : P x q=P low q+P high q := by rw [hP,ha,Pi.add_apply]
    by_cases h : c< |P x q|
    · have hTr := abs_add_le (P low q) (P high q)
      rw [←he] at hTr
      have hUp : |P x q|≤2*|P high q| := by linarith
      rw [tailPower,if_pos h,←Real.mul_rpow (by norm_num : 0≤(2:ℝ)) (abs_nonneg _)]
      exact Real.rpow_le_rpow (abs_nonneg _) hUp (by norm_num)
    · rw [tailPower,if_neg h]
      positivity
  unfold physicalTailMoment
  calc
    _ ≤ ∫ q,(2:ℝ)^(3/2:ℝ)*|P high q|^(3/2:ℝ)∂surfaceMeasure M :=
      integral_mono_ae (tailPower_integrable hM (P x) c)
        ((tailPower_integrable_L2 hM (P high)).const_mul _) hAE
    _ ≤ (2:ℝ)^(3/2:ℝ)* ∫ q,|high q|^(3/2:ℝ)∂surfaceMeasure M := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (fullP_threeHalf_moment hM ht high) (by positivity)
    _ = _ := by rw [highTail_moment]; rfl

end YauGap.Frequency
