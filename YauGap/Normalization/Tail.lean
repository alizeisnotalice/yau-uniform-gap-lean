module

public import YauGap.Normalization.Scaling
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Summable amplitude tails and the small-scale exclusion -/

@[expose] public noncomputable section

open scoped BigOperators ENNReal MeasureTheory
open Function MeasureTheory Set

namespace YauGap.Normalization

/-- The geometric constant for a positive power of the dyadic amplitude. -/
def dyadicTailConstant (p : ℝ) : ℝ := (1-((2:ℝ)^p)⁻¹)⁻¹

theorem dyadicTailConstant_pos {p : ℝ} (hp : 0 < p) : 0 < dyadicTailConstant p := by
  have h := Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hp
  exact inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ h))

private def dyadicPrefixEquiv (k : ℤ) : ℕ ≃ {j : ℤ // j ≤ k} where
  toFun n := ⟨k-n, by omega⟩
  invFun j := (k-j.1).toNat
  left_inv n := by change (k-(k-(n:ℤ))).toNat = n; omega
  right_inv j := by
    apply Subtype.ext
    have hj := j.2
    change k-(((k-j.1).toNat:ℕ):ℤ) = j.1
    omega

/-- Summing a positive power over all dyadic amplitudes below a cutoff. -/
theorem tsum_dyadic_amplitude_le {p R : ℝ} (hp : 0 < p) (hR : 0 < R) :
    (∑' j : {j : ℤ // amplitude j ≤ R}, ENNReal.ofReal ((amplitude j.1)^p)) ≤
      ENNReal.ofReal (dyadicTailConstant p * R^p) := by
  obtain ⟨k,hk⟩ := exists_mem_Ico_zpow hR (by norm_num : (1:ℝ)<2)
  have hk₁ : amplitude k ≤ R := hk.1
  have hk₂ : R < amplitude (k+1) := hk.2
  let ι : {j : ℤ // amplitude j ≤ R} → {j : ℤ // j ≤ k} := fun j =>
    ⟨j.1, by
      by_contra! hx
      exact (hk₂.trans_le ((amplitude_strictMono.monotone (by omega)).trans j.2)).false⟩
  have hι : Injective ι := fun i j h => Subtype.ext (congrArg (fun x : {j : ℤ // j ≤ k} => (x:ℤ)) h)
  refine (tsum_comp_le_tsum_of_injective hι (fun j : {j : ℤ // j ≤ k} =>
    ENNReal.ofReal ((amplitude j.1)^p))).trans ?_
  rw [← (dyadicPrefixEquiv k).tsum_eq]
  let b := (2:ℝ)^p
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) hp
  have hb₀ : 0 < b := zero_lt_one.trans hb
  have hratio : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  have he (n : ℕ) : (amplitude ((dyadicPrefixEquiv k n).1))^p =
      (amplitude k)^p*(b⁻¹)^n := by
    change ((2:ℝ)^(k-(n:ℤ)))^p = ((2:ℝ)^k)^p*(b⁻¹)^n
    rw [← Real.rpow_zpow_comm (by norm_num) p (k-(n:ℤ)),
      ← Real.rpow_zpow_comm (by norm_num) p k]
    change b^(k-(n:ℤ)) = b^k*(b⁻¹)^n
    rw [zpow_sub₀ hb₀.ne', zpow_natCast, inv_pow, div_eq_mul_inv]
  calc
    (∑' n : ℕ, ENNReal.ofReal (amplitude ((dyadicPrefixEquiv k n).1)^p)) =
        ENNReal.ofReal ((amplitude k)^p * dyadicTailConstant p) := by
      simp_rw [he, ENNReal.ofReal_mul (Real.rpow_nonneg (amplitude_pos k).le _)]
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg
        (fun _ => by positivity) (summable_geometric_of_lt_one (by positivity) hratio),
        tsum_geometric_of_lt_one (by positivity) hratio, ← ENNReal.ofReal_mul
          (Real.rpow_nonneg (amplitude_pos k).le _)]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (amplitude_pos k).le _)]
      rfl
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (amplitude_pos k).le hk₁ hp.le) (dyadicTailConstant_pos hp).le)

variable {X : Type*} [MeasurableSpace X]

def amplitudeTail (τ : Measure X) (v : X → ℝ) (c : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in {x | c < |v x|}, ENNReal.ofReal (|v x|^(3/2:ℝ)) ∂τ

theorem amplitudeTail_anti (τ : Measure X) (v : X → ℝ) {a b : ℝ} (h : a ≤ b) :
    amplitudeTail τ v b ≤ amplitudeTail τ v a :=
  lintegral_mono_set (fun _ hx => h.trans_lt hx)

theorem integral_amplitudeTail_le {τ : Measure X} {v : X → ℝ} {c B : ℝ}
    (h : amplitudeTail τ v c ≤ ENNReal.ofReal B) (hB : 0 ≤ B) :
    (∫ x in {x | c < |v x|}, |v x|^(3/2:ℝ) ∂τ) ≤ B := by
  by_cases hi : IntegrableOn (fun x => |v x|^(3/2:ℝ)) {x | c < |v x|} τ
  · rw [amplitudeTail, ← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg (v x)) _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp h
  · exact (integral_undef hi).le.trans hB

/-- The weighted moments of all scaled traces have a uniform bound, whenever
each mask takes values in ([0,1]). Signs can vary with the dyadic level. -/
theorem weighted_amplitudeTail_le (τ : Measure X) (u : X → ℝ) (hu : Measurable u)
    (hu₂ : Integrable (fun x => (u x)^2) τ) (h₂ : (∫ x, (u x)^2 ∂τ) = 1)
    (m : ℤ → X → ℝ) (hm : ∀ j, Measurable (m j))
    (hmI : ∀ j x, m j x ∈ Icc (0:ℝ) 1)
    (ε : ℤ → ℝ) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    {c : ℝ} (hc : 0 < c) :
    let q := amplitudeWeight τ u
    (∑' j, ENNReal.ofReal (q j) *
      amplitudeTail (selectedMeasure τ (amplitude j) (q j))
        (scaledValue u (m j) (amplitude j) (ε j)) c) ≤
      ENNReal.ofReal (dyadicTailConstant (1/2) * c^(-1/2:ℝ)) := by
  classical
  let q := amplitudeWeight τ u
  let B := dyadicTailConstant (1/2) * c^(-1/2:ℝ)
  let p : ℝ := 3/2
  let v (j : ℤ) := scaledValue u (m j) (amplitude j) (ε j)
  let S (j : ℤ) := {x | c*amplitude j < |u x|}
  let F (j : ℤ) (x : X) := S j |>.indicator
    (fun y => ENNReal.ofReal ((amplitude j)^(1/2:ℝ) * |u y|^p)) x
  have hF (j : ℤ) : Measurable (F j) := by
    have hS : MeasurableSet (S j) := measurableSet_lt measurable_const
      (by simpa only [Real.norm_eq_abs] using hu.norm)
    have hv : Continuous (fun t : ℝ => |t|^p) :=
      continuous_abs.rpow_const (fun _ => Or.inr (by norm_num [p]))
    exact ((hv.measurable.comp hu).const_mul _).ennreal_ofReal.indicator hS
  have hterm (j : ℤ) : ENNReal.ofReal (q j) *
      amplitudeTail (selectedMeasure τ (amplitude j) (q j)) (v j) c ≤ ∫⁻ x, F j x ∂τ := by
    by_cases hj : 0 < q j
    · have ha := amplitude_pos j
      have hvm : Measurable (v j) := by
        unfold v scaledValue
        fun_prop
      let T := {x | c < |v j x|}
      have hT : MeasurableSet T := measurableSet_lt measurable_const
        (by simpa only [Real.norm_eq_abs] using hvm.norm)
      have hV : Measurable (fun x => ENNReal.ofReal (|v j x|^p)) :=
        ((continuous_abs.rpow_const (fun _ => Or.inr (by norm_num [p]))).measurable.comp
          hvm).ennreal_ofReal
      change _ * (∫⁻ x in T, ENNReal.ofReal (|v j x|^p) ∂selectedMeasure τ (amplitude j) (q j)) ≤ _
      rw [← lintegral_indicator hT, selectedMeasure, lintegral_smul_measure, smul_eq_mul,
        ← mul_assoc, ← ENNReal.ofReal_mul hj.le, show q j * (amplitude j ^ 2/q j) = amplitude j^2 by
          field_simp [hj.ne'], ← lintegral_const_mul _ (hV.indicator hT)]
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (amplitude j ^ 2) *
        T.indicator (fun y => ENNReal.ofReal (|v j y|^p)) x ≤ F j x
      by_cases hx : x ∈ T
      · have hsign : |ε j| = 1 := by rcases hε j with he | he <;> simp [he]
        have hab : |v j x| = |u x|/(amplitude j) * m j x := by
          change |scaledValue u (m j) (amplitude j) (ε j) x| = _
          rw [scaledValue, abs_mul, abs_mul, abs_div, hsign, one_mul, abs_of_pos ha,
            abs_of_nonneg (hmI j x).1]
        have hh : |v j x| ≤ |u x|/(amplitude j) := by
          rw [hab]
          exact mul_le_of_le_one_right (by positivity) (hmI j x).2
        have hxS : x ∈ S j := by
          have ht : c < |v j x| := hx
          exact (lt_div_iff₀ ha).mp (ht.trans_le hh)
        rw [indicator_of_mem hx]
        change _ ≤ Set.indicator (S j) _ x
        rw [indicator_of_mem hxS, ← ENNReal.ofReal_mul (sq_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hh (by norm_num [p]))
          (sq_nonneg _)).trans_eq ?_
        rw [Real.div_rpow (abs_nonneg _) ha.le, mul_div_left_comm, ← Real.rpow_natCast,
          ← Real.rpow_sub ha]
        norm_num [p]
        exact mul_comm _ _
      · rw [indicator_of_notMem hx, mul_zero]
        exact zero_le
    · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hj),zero_mul]
      exact zero_le
  change (∑' j, _) ≤ ENNReal.ofReal B
  refine (tsum_le_tsum hterm).trans ?_
  rw [← lintegral_tsum fun j => (hF j).aemeasurable]
  have hb : 0 ≤ B := by dsimp [B]; positivity [dyadicTailConstant_pos (by norm_num : 0 < (1/2:ℝ))]
  have hpt (x : X) : (∑' j, F j x) ≤ ENNReal.ofReal B * ENNReal.ofReal ((u x)^2) := by
    by_cases hx : u x = 0
    · have hzero (j : ℤ) : F j x = 0 := by
        exact indicator_of_notMem (show x ∉ S j by
          change ¬ c*amplitude j < |u x|
          simp [hx, not_lt.mpr (mul_nonneg hc.le (amplitude_pos j).le)]) _
      simp [hzero]
    · let R := |u x|/c
      have hR : 0 < R := div_pos (abs_pos.mpr hx) hc
      have hup (j : ℤ) : F j x ≤ ENNReal.ofReal (|u x|^p) *
          Set.indicator {j : ℤ | amplitude j ≤ R}
            (fun j => ENNReal.ofReal (amplitude j ^ (1/2:ℝ))) j := by
        by_cases hxS : x ∈ S j
        · have hRj : j ∈ {j : ℤ | amplitude j ≤ R} := by
            have ht : c*amplitude j < |u x| := hxS
            exact (le_div_iff₀ hc).mpr (by linarith)
          change Set.indicator (S j) _ x ≤ _
          rw [indicator_of_mem hxS, indicator_of_mem hRj, ← ENNReal.ofReal_mul
            (Real.rpow_nonneg (abs_nonneg _) _),mul_comm]
        · change Set.indicator (S j) _ x ≤ _
          rw [indicator_of_notMem hxS]
          exact zero_le
      refine (tsum_le_tsum hup).trans ?_
      rw [ENNReal.tsum_mul_left, ← tsum_subtype]
      refine (mul_le_mul_of_nonneg_left (tsum_dyadic_amplitude_le (by norm_num : 0 < (1/2:ℝ)) hR) zero_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), ← ENNReal.ofReal_mul hb]
      congr 1
      change |u x| ^ p * (dyadicTailConstant (1/2) * ((|u x|/c)^(1/2:ℝ))) =
        (dyadicTailConstant (1/2) * c^(-1/2:ℝ)) * (u x)^2
      have huEq : |u x|^p * |u x|^(1/2:ℝ) = (u x)^2 := by
        rw [← Real.rpow_add (abs_pos.mpr hx)]
        norm_num [p, Real.rpow_two, sq_abs]
      have hcEq : c^(-1/2:ℝ) = (c^(1/2:ℝ))⁻¹ := by
        rw [show (-1/2:ℝ) = -(1/2:ℝ) by ring,Real.rpow_neg hc.le]
      rw [Real.div_rpow (abs_nonneg _) hc.le,hcEq,← huEq]
      ring
  refine (lintegral_mono hpt).trans_eq ?_
  rw [lintegral_const_mul _ (hu.pow_const 2).ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hu₂ (ae_of_all _ fun x => sq_nonneg (u x)),
      h₂, ENNReal.ofReal_one, mul_one]

end YauGap.Normalization
