module

public import YauGap.Sampling.VolumeCover
public import YauGap.Sampling.VolumeSum
public import YauGap.Sampling.VolumeTonelli

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Metric Set
open scoped BigOperators Classical ENNReal

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- Convert the pointwise estimate on one radius-shell cell to its
integrated bound. The spatial density weight is produced inside the
proof from the unweighted local estimate. -/
theorem weighted_volume_cost_on_cell (ν μ : Measure X)
    [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (n j k : ℕ) {σ d₀ A a V : ℝ} (C₁ C₂ : ℝ≥0∞)
    (hn : 0 < n) (hσ : 0 < σ) (hd₀ : 0 < d₀) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hA : 1 ≤ A) (_hV : 0 ≤ V) (hC₂ : C₂ ≠ ∞)
    (hmon : RadialMassGrowth μ n d₀ A)
    (maximal value trace heat : X → ℝ≥0∞) (hmaximal : Measurable maximal)
    (htrace : Measurable trace) (hheat : Measurable heat)
    (hvol : ∀ y, ν (closedBall y (3 * volumeDyadicRadius (d₀ / 4) j)) ≤
      ENNReal.ofReal (V * volumeDyadicRadius (d₀ / 4) j ^ (n + 1)))
    (hpoint : ∀ x ∈ volumeCostCell μ n σ d₀ a (j, k),
      let r := volumeDyadicRadius (d₀ / 4) j
      let B := closedBall x (volumeShellRadius r k)
      value x ≤ C₁ * ENNReal.ofReal (r ^ 2) * maximal x +
        C₂ * ENNReal.ofReal (1 / μ.real B) * (∫⁻ y in B, trace y + heat y ∂μ)) :
    (∫⁻ x in volumeCostCell μ n σ d₀ a (j, k),
      ENNReal.ofReal (σ / densityRadius μ n σ d₀ x ^ 2) * value x ∂ν) ≤
      (C₁ * ENNReal.ofReal σ) * (∫⁻ x in volumeCostCell μ n σ d₀ a (j, k), maximal x ∂ν) +
      (C₂ * ENNReal.ofReal (V / a)) * (1 / 2 : ℝ≥0∞) ^ k *
        (∫⁻ y in volumeDensityWindow μ n σ d₀ a A j k, trace y + heat y ∂μ) := by
  let r := volumeDyadicRadius (d₀ / 4) j
  let R := volumeShellRadius r k
  let S := volumeCostCell μ n σ d₀ a (j, k)
  let W := volumeDensityWindow μ n σ d₀ a A j k
  let f (y : X) := trace y + heat y
  let w (x : X) := ENNReal.ofReal (σ / (r ^ 2 * μ.real (closedBall x R)))
  let lowerMass := (2 : ℝ) ^ k * (a * σ * r ^ (n - 1))
  let coeff := ENNReal.ofReal (σ / (r ^ 2 * lowerMass))
  let volBound := ENNReal.ofReal (V * r ^ (n + 1))
  have hr : 0 < r := volumeDyadicRadius_pos (by positivity) j
  have hm : 0 < lowerMass := by dsimp [lowerMass]; positivity
  have hf : Measurable f := htrace.add hheat
  obtain ⟨ε, hε, hradpos⟩ :=
    densityRadius_uniform_pos_of_radial_growth μ hn hσ hd₀ (by linarith) hmon
  have hS : MeasurableSet S := measurableSet_volumeCostCell μ n hσ.le hd₀.le hε hradpos _
  have hW : MeasurableSet W := measurableSet_volumeDensityWindow μ n hσ.le hd₀.le hε hradpos j k
  have hmass (x : X) (hx : x ∈ S) : lowerMass ≤ μ.real (closedBall x R) :=
    volumeCostCell_mass_lower μ n j k hσ hd₀ ha ha₁ hx
  have hw (x : X) (hx : x ∈ S) : w x ≤ coeff :=
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hσ.le (by positivity)
      (mul_le_mul_of_nonneg_left (hmass x hx) (sq_nonneg r)))
  have hRv (y : X) : ν (closedBall y R) ≤ volBound :=
    (measure_mono (closedBall_subset_closedBall (volumeShellRadius_bounds hr k).2.le)).trans (hvol y)
  have hlocal (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ closedBall x R) : y ∈ W :=
    volumeCostCell_incidence_localized μ n j k hn hσ hd₀ ha.le hA hmon hx hy
  have hcoeff : coeff * volBound = ENNReal.ofReal (V / a) * (1 / 2 : ℝ≥0∞) ^ k := by
    dsimp [coeff, volBound, lowerMass]
    rw [← ENNReal.ofReal_mul (by positivity), volume_shell_cost_cancellation n k hr hσ ha hn V,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num [ENNReal.ofReal_div_of_pos, mul_comm]
  have hscaled (x : X) (hx : x ∈ S) :
      ENNReal.ofReal (σ / densityRadius μ n σ d₀ x ^ 2) * value x ≤
        (C₁ * ENNReal.ofReal σ) * maximal x +
          C₂ * (w x * ∫⁻ y in closedBall x R, f y ∂μ) := by
    have hdx : r ≤ densityRadius μ n σ d₀ x := hx.1.1.1
    have hpow : r ^ 2 ≤ densityRadius μ n σ d₀ x ^ 2 := pow_le_pow_left₀ hr.le hdx 2
    have hrd : σ / densityRadius μ n σ d₀ x ^ 2 ≤ σ / r ^ 2 :=
      div_le_div_of_nonneg_left hσ.le (by positivity) hpow
    have hmasspos : 0 < μ.real (closedBall x R) := hm.trans_le (hmass x hx)
    have hcancel : ENNReal.ofReal (σ / r ^ 2) * ENNReal.ofReal (r ^ 2) = ENNReal.ofReal σ := by
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀]
      exact pow_ne_zero _ hr.ne'
    have hweight : ENNReal.ofReal (σ / r ^ 2) * ENNReal.ofReal (1 / μ.real (closedBall x R)) =
        w x := by
      dsimp [w]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    calc
      ENNReal.ofReal (σ / densityRadius μ n σ d₀ x ^ 2) * value x ≤
          ENNReal.ofReal (σ / r ^ 2) * value x := by gcongr
      _ ≤ ENNReal.ofReal (σ / r ^ 2) *
            (C₁ * ENNReal.ofReal (r ^ 2) * maximal x +
              C₂ * ENNReal.ofReal (1 / μ.real (closedBall x R)) *
                (∫⁻ y in closedBall x R, f y ∂μ)) := by
        gcongr
        exact hpoint x hx
      _ = (C₁ * ENNReal.ofReal σ) * maximal x +
          C₂ * (w x * ∫⁻ y in closedBall x R, f y ∂μ) := by
        rw [mul_add]
        congr 1
        · rw [← hcancel]
          ac_rfl
        · rw [← hweight]
          ac_rfl
  have hI : (∫⁻ x in S, ENNReal.ofReal (σ / densityRadius μ n σ d₀ x ^ 2) * value x ∂ν) ≤
      (C₁ * ENNReal.ofReal σ) * (∫⁻ x in S, maximal x ∂ν) +
        C₂ * (∫⁻ x in S, w x * ∫⁻ y in closedBall x R, f y ∂μ ∂ν) := by
    have hb : Measurable (fun x => (C₁ * ENNReal.ofReal σ) * maximal x) :=
      measurable_const.mul hmaximal
    rw [← lintegral_const_mul _ hmaximal, ← lintegral_const_mul' _ _ hC₂,
      ← lintegral_add_left hb]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with x hx
    exact hscaled x hx
  have hT := setLIntegral_weighted_closedBall_le_of_localization ν μ S W hS hW R volBound
    coeff f w hf hw hRv hlocal
  refine hI.trans ?_
  apply add_le_add le_rfl
  calc
    C₂ * (∫⁻ x in S, w x * ∫⁻ y in closedBall x R, f y ∂μ ∂ν) ≤
        C₂ * ((coeff * volBound) * ∫⁻ y in W, f y ∂μ) := by gcongr
    _ = _ := by rw [hcoeff]; ac_rfl

/-- Sum the exact weighted volume cost over the dyadic radius and shell
partition. The input is the unweighted pointwise local heat estimate for
each center and the heat Dirichlet estimate at each radius. -/
theorem weighted_volume_cost_from_local_heat_estimates (ν μ : Measure X)
    [IsFiniteMeasure ν] [IsFiniteMeasure μ] (n M : ℕ)
    {σ d₀ A a V : ℝ} (C₁ C₂ E : ℝ≥0∞)
    (hn : 0 < n) (hσ : 0 < σ) (hd₀ : 0 < d₀) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hA : 1 ≤ A) (hV : 0 ≤ V) (hC₂ : C₂ ≠ ∞)
    (hM : (1 + A * a) * (A * 5 ^ n) ≤ (2 : ℝ) ^ M)
    (hmon : RadialMassGrowth μ n d₀ A)
    (maximal value trace : X → ℝ≥0∞) (heat : ℕ → X → ℝ≥0∞)
    (hmaximal : Measurable maximal) (htrace : Measurable trace) (hheat : ∀ j, Measurable (heat j))
    (hvol : ∀ j y, ν (closedBall y (3 * volumeDyadicRadius (d₀ / 4) j)) ≤
      ENNReal.ofReal (V * volumeDyadicRadius (d₀ / 4) j ^ (n + 1)))
    (hpoint : ∀ j k x, x ∈ volumeCostCell μ n σ d₀ a (j, k) →
      let r := volumeDyadicRadius (d₀ / 4) j
      let B := closedBall x (volumeShellRadius r k)
      value x ≤ C₁ * ENNReal.ofReal (r ^ 2) * maximal x +
        C₂ * ENNReal.ofReal (1 / μ.real B) * (∫⁻ y in B, trace y + heat j y ∂μ))
    (herror : ∀ j, (∫⁻ x, heat j x ∂μ) ≤ E * ENNReal.ofReal (volumeDyadicRadius (d₀ / 4) j ^ 2)) :
    (∫⁻ x in {x | densityRadius μ n σ d₀ x < d₀ / 4},
      ENNReal.ofReal (σ / densityRadius μ n σ d₀ x ^ 2) * value x ∂ν) ≤
        (C₁ * ENNReal.ofReal σ) * (∫⁻ x, maximal x ∂ν) +
        (C₂ * ENNReal.ofReal (V / a)) *
          ((∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k * ((M + (k + 1) * (n + 1) + 1 : ℕ) : ℝ≥0∞)) *
            (∫⁻ y, trace y ∂μ) +
          (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k) *
            (E * ∑' j : ℕ, ENNReal.ofReal (volumeDyadicRadius (d₀ / 4) j ^ 2))) := by
  let S := volumeCostCell μ n σ d₀ a
  let W := volumeDensityWindow μ n σ d₀ a A
  let cost (x : X) := ENNReal.ofReal (σ / densityRadius μ n σ d₀ x ^ 2) * value x
  let C := C₁ * ENNReal.ofReal σ
  let D := C₂ * ENNReal.ofReal (V / a)
  let w (k : ℕ) : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) ^ k
  let Tr (j k : ℕ) := ∫⁻ y in W j k, trace y + heat j y ∂μ
  obtain ⟨ε, hε, hradpos⟩ :=
    densityRadius_uniform_pos_of_radial_growth μ hn hσ hd₀ (by linarith) hmon
  have hS : ∀ p, MeasurableSet (S p) := measurableSet_volumeCostCell μ n hσ.le hd₀.le hε hradpos
  have hW : ∀ j k, MeasurableSet (W j k) :=
    measurableSet_volumeDensityWindow μ n hσ.le hd₀.le hε hradpos
  have hdis := volumeCostCell_pairwiseDisjoint μ n (σ := σ) (a := a) hd₀.le
  have hunion : (⋃ p, S p) = {x | densityRadius μ n σ d₀ x < d₀ / 4} :=
    iUnion_volumeCostCell μ n hσ hd₀ ha ha₁ (fun x => hε.trans_le (hradpos x))
  have hsumG : (∑' p : ℕ × ℕ, ∫⁻ x in S p, maximal x ∂ν) ≤ ∫⁻ x, maximal x ∂ν := by
    rw [← lintegral_iUnion hS hdis]
    exact setLIntegral_le_lintegral _ _
  have hsumW (k : ℕ) (x : X) (s : Finset ℕ) :
      (s.filter (fun j => x ∈ W j k)).card ≤ M + (k + 1) * (n + 1) + 1 := by
    have hApos : 0 < A := zero_lt_one.trans_le hA
    apply card_volumeDyadic_density_window_le _ (R := d₀ / 4)
      (ρ := densityRadius μ n σ d₀ x) (C := 1 + A * a) (D := A * 5 ^ n)
      k (n + 1) M (by positivity) (by positivity) (by positivity) hM
    intro j hj
    exact (Finset.mem_filter.1 hj).2
  have hbudget := volume_trace_and_heat_sum_le μ W trace heat (d₀ / 4) M (n + 1) E hW htrace
    hsumW herror
  calc
    (∫⁻ x in {x | densityRadius μ n σ d₀ x < d₀ / 4}, cost x ∂ν) =
        ∑' p : ℕ × ℕ, ∫⁻ x in S p, cost x ∂ν := by
      rw [← hunion, lintegral_iUnion hS hdis]
    _ ≤ ∑' p : ℕ × ℕ, (C * (∫⁻ x in S p, maximal x ∂ν) + D * w p.2 * Tr p.1 p.2) := by
      apply tsum_le_tsum
      intro p
      exact weighted_volume_cost_on_cell ν μ n p.1 p.2 C₁ C₂ hn hσ hd₀ ha ha₁ hA hV hC₂ hmon
        maximal value trace (heat p.1) hmaximal htrace (hheat p.1) (hvol p.1) (hpoint p.1 p.2)
    _ = C * (∑' p : ℕ × ℕ, ∫⁻ x in S p, maximal x ∂ν) +
        D * (∑' k : ℕ, ∑' j : ℕ, w k * Tr j k) := by
      rw [tsum_add, ENNReal.tsum_mul_left]
      congr 1
      simp_rw [mul_assoc D]
      rw [ENNReal.tsum_mul_left]
      apply congrArg (fun b => D * b)
      calc
        (∑' i : ℕ × ℕ, w i.2 * Tr i.1 i.2) = ∑' j : ℕ, ∑' k : ℕ, w k * Tr j k :=
          ENNReal.tsum_prod'
        _ = _ := ENNReal.tsum_comm
    _ ≤ _ := by gcongr

end YauGap.Sampling
