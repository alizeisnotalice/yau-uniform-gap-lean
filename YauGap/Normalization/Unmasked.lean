module

public import YauGap.Normalization.Scaling
public import Mathlib.Order.Filter.Finite
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The unmasked branch of value-range normalization -/

@[expose] public noncomputable section

open scoped BigOperators ENNReal MeasureTheory Topology
open Filter Function MeasureTheory Set

namespace YauGap.Normalization

variable {X : Type*} [MeasurableSpace X]

private theorem compact_value_mass {τ : Measure X} [IsProbabilityMeasure τ]
    {u : X → ℝ} (hu : Measurable u) (hI : Integrable (fun x => |u x|) τ)
    (hI₂ : Integrable (fun x => (u x)^2) τ) (h₂ : (∫ x, (u x)^2 ∂τ) = 1)
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hu1 : d ≤ ∫ x, |u x| ∂τ) :
    d^2/8 ≤ ∫ x in {x | d/4 ≤ |u x| ∧ |u x| ≤ 4/d}, (u x)^2 ∂τ := by
  let S := {x | d/4 ≤ |u x| ∧ |u x| ≤ 4/d}
  have hS : MeasurableSet S :=
    measurableSet_Icc.preimage (by simpa only [Real.norm_eq_abs] using hu.norm)
  have hT (x : X) : |u x| ≤ d/4 + (d/4)*(u x)^2 + S.indicator (fun x => |u x|) x := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      linarith [mul_nonneg (show 0 ≤ d/4 by positivity) (sq_nonneg (u x))]
    · rw [indicator_of_notMem hx, add_zero]
      change ¬(d/4 ≤ |u x| ∧ |u x| ≤ 4/d) at hx
      rcases not_and_or.mp hx with h | h
      · linarith [mul_nonneg (show 0 ≤ d/4 by positivity) (sq_nonneg (u x)), lt_of_not_ge h]
      · have hb := (div_lt_iff₀ hd).mp (lt_of_not_ge h)
        have h := mul_le_mul_of_nonneg_right hb.le (abs_nonneg (u x))
        rw [mul_right_comm, ← pow_two, sq_abs] at h
        linarith
  have hW := integral_mono hI (((integrable_const (d/4)).add (hI₂.const_mul (d/4))).add
    (hI.indicator hS)) hT
  change (∫ x, |u x| ∂τ) ≤
    ∫ x, (d/4 + (d/4)*(u x)^2) + S.indicator (fun y => |u y|) x ∂τ at hW
  have hconst : Integrable (fun _ : X => d/4) τ := integrable_const _
  have hscale : Integrable (fun x => (d/4)*(u x)^2) τ := hI₂.const_mul _
  have hplus : Integrable (fun x => d/4 + (d/4)*(u x)^2) τ := hconst.add hscale
  rw [integral_add hplus (hI.indicator hS), integral_add hconst hscale, integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul, h₂, mul_one,
    integral_indicator hS] at hW
  have hL : d/2 ≤ ∫ x in S, |u x| ∂τ := by linarith
  have hm := mul_le_mul_of_nonneg_left hL (show 0 ≤ d/4 by positivity)
  refine (show d^2/8 ≤ (d/4)*(∫ x in S, |u x| ∂τ) by nlinarith).trans ?_
  rw [← integral_const_mul]
  apply setIntegral_mono_on (hI.const_mul _).integrableOn hI₂.integrableOn hS
  intro x hx
  exact (mul_le_mul_of_nonneg_right hx.1 (abs_nonneg (u x))).trans_eq
    (by rw [← sq, sq_abs])

private theorem exists_uniform_bin_prefix (d : ℝ) (hd : 0 < d) :
    ∃ J : Finset ℤ, ∀ t : ℝ, d/4 ≤ |t| → |t| ≤ 4/d →
      ∃ j ∈ J, amplitude j ≤ |t| ∧ |t| < 2*amplitude j := by
  obtain ⟨l,hl⟩ := exists_mem_Ico_zpow (show 0 < d/4 by positivity) (by norm_num : (1:ℝ)<2)
  obtain ⟨r,hr⟩ := exists_mem_Ico_zpow (show 0 < 4/d by positivity) (by norm_num : (1:ℝ)<2)
  refine ⟨Finset.Icc l r,fun t ht₀ ht₁ => ?_⟩
  obtain ⟨j,hj⟩ := exists_mem_Ico_zpow (lt_of_lt_of_le (show 0<d/4 by positivity) ht₀)
    (by norm_num : (1:ℝ)<2)
  have hlow : l ≤ j := by
    by_contra! hjl
    have h := amplitude_strictMono.monotone (Int.add_one_le_iff.mpr hjl)
    exact (hj.2.trans_le (h.trans (hl.1.trans ht₀))).false
  have hhigh : j ≤ r := by
    by_contra! hrj
    have h := amplitude_strictMono.monotone (Int.add_one_le_iff.mpr hrj)
    exact (hr.2.trans_le (h.trans (hj.1.trans ht₁))).false
  refine ⟨j,Finset.mem_Icc.mpr ⟨hlow,hhigh⟩,hj.1,?_⟩
  rw [← amplitude_succ]
  exact hj.2

/-- A positive area-probability L¹ lower bound selects one fixed dyadic bin on a
strictly increasing subsequence, with a uniform positive squared-mass weight. -/
theorem exists_fixed_amplitude_subsequence (τ : ℕ → Measure X) [∀ i, IsProbabilityMeasure (τ i)]
    (u : ℕ → X → ℝ) (hu : ∀ i, Measurable (u i))
    (hI : ∀ i, Integrable (fun x => |u i x|) (τ i))
    (hI₂ : ∀ i, Integrable (fun x => (u i x)^2) (τ i))
    (h₂ : ∀ i, (∫ x, (u i x)^2 ∂τ i) = 1)
    {d : ℝ} (hd : 0 < d) (hfreq : ∃ᶠ i in atTop, d ≤ ∫ x, |u i x| ∂τ i) :
    ∃ (k : ℕ → ℕ) (j : ℤ) (q : ℝ), StrictMono k ∧ 0 < q ∧
      ∀ i, q ≤ amplitudeWeight (τ (k i)) (u (k i)) j := by
  classical
  let c := min d 1
  have hc : 0 < c := lt_min hd zero_lt_one
  have hc1 : c ≤ 1 := min_le_right _ _
  obtain ⟨J,hJ⟩ := exists_uniform_bin_prefix c hc
  let q := c^2/(16*(J.card+1))
  have hq : 0 < q := by positivity
  have hchoose : ∃ᶠ i in atTop, ∃ j ∈ J, q ≤ amplitudeWeight (τ i) (u i) j := by
    apply hfreq.mono
    intro i hi
    let K := {x | c/4 ≤ |u i x| ∧ |u i x| ≤ 4/c}
    have hK : K ⊆ ⋃ j ∈ J, amplitudeBand (u i) j := by
      intro x hx
      obtain ⟨j,hj,hxj⟩ := hJ (u i x) hx.1 hx.2
      exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hxj⟩⟩
    have hsum : c^2/8 ≤ ∑ j ∈ J, amplitudeWeight (τ i) (u i) j := by
      refine (compact_value_mass (hu i) (hI i) (hI₂ i) (h₂ i) hc hc1 ((min_le_left _ _).trans hi)).trans ?_
      have hbound := setIntegral_mono_set (hI₂ i).integrableOn
        (Eventually.of_forall fun x => sq_nonneg (u i x)) (Eventually.of_forall hK)
      refine hbound.trans_eq ?_
      rw [integral_biUnion_finset]
      · rfl
      · exact fun j _ => measurableSet_amplitudeBand (hu i) j
      · exact (amplitudeBand_pairwiseDisjoint (u i)).set_pairwise J
      · exact fun _ _ => (hI₂ i).integrableOn
    by_contra! h
    have hs := (Finset.sum_le_sum (g := fun _ => q) (fun j hj => (h j hj).le))
    have hlt : (∑ _j ∈ J, q) < c^2/8 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      dsimp [q]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity)).mpr
      nlinarith only [sq_pos_of_pos hc]
    exact (hsum.trans hs).not_gt hlt
  obtain ⟨j,_,hj⟩ := (frequently_exists_finset J).mp hchoose
  obtain ⟨k,hk,hqk⟩ := extraction_of_frequently_atTop hj
  exact ⟨k,j,q,hk,hq,hqk⟩

private theorem tailMoment_le_sq {τ : Measure X} {v : X → ℝ}
    (hv : Measurable v) (hI : Integrable (fun x => (v x)^2) τ)
    {c : ℝ} (hc : 0 < c) :
    (∫ x in {x | c < |v x|}, |v x| ^ (3/2:ℝ) ∂τ) ≤
      c ^ (-1/2:ℝ) * ∫ x, (v x)^2 ∂τ := by
  let S := {x | c < |v x|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (by
    simpa only [Real.norm_eq_abs] using hv.norm)
  have hp (x : X) (hx : x ∈ S) : |v x| ^ (3/2:ℝ) ≤ c^(-1/2:ℝ)*(v x)^2 := by
    have hx' : c < |v x| := hx
    have hm := Real.rpow_le_rpow_of_nonpos hc hx'.le (show (-1/2:ℝ) ≤ 0 by norm_num)
    have hpos := hc.trans hx'
    calc
      |v x| ^ (3/2:ℝ) = |v x| ^ (-1/2:ℝ) * (v x)^2 := by
        rw [← sq_abs (v x), ← Real.rpow_natCast, ← Real.rpow_add hpos]
        congr 1
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
  have hdom : Integrable (fun x => c^(-1/2:ℝ)*(v x)^2) (τ.restrict S) :=
    (hI.const_mul _).integrableOn
  have hI' : Integrable (fun x => |v x| ^ (3/2:ℝ)) (τ.restrict S) :=
    hdom.mono' (((continuous_abs.rpow_const
      (fun _ => Or.inr (by norm_num : 0 ≤ (3/2:ℝ)))).measurable.comp hv).aestronglyMeasurable)
      ((ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        exact hp x hx))
  refine (setIntegral_mono_on hI' hdom hS hp).trans ?_
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hc.le _)
  exact setIntegral_le_integral hI (Eventually.of_forall fun x => sq_nonneg (v x))

/-- The unmasked selection, with a fixed dyadic level, signed central mass, small
scale, exact zero mean and simultaneous positive-threshold tails. The loss in the
squared norms is bounded by the reciprocal of the selected bin weight. -/
theorem exists_unmasked_normalization (τ : ℕ → Measure X) [∀ i, IsProbabilityMeasure (τ i)]
    (u : ℕ → X → ℝ) (hu : ∀ i, Measurable (u i))
    (hI : ∀ i, Integrable (fun x => |u i x|) (τ i))
    (hI₂ : ∀ i, Integrable (fun x => (u i x)^2) (τ i))
    (h₂ : ∀ i, (∫ x, (u i x)^2 ∂τ i) = 1)
    (hmean : ∀ i, (∫ x, u i x ∂τ i) = 0)
    (s : ℕ → ℝ) (hs : ∀ i, 0 < s i) (hs₀ : Tendsto s atTop (𝓝 0))
    {d : ℝ} (hd : 0 < d) (hfreq : ∃ᶠ i in atTop, d ≤ ∫ x, |u i x| ∂τ i) :
    ∃ (k : ℕ → ℕ) (j : ℤ) (q₀ : ℝ) (ε : ℕ → ℝ), StrictMono k ∧ 0 < q₀ ∧
      let a := amplitude j
      let q := fun i => amplitudeWeight (τ (k i)) (u (k i)) j
      let μ := fun i => selectedMeasure (τ (k i)) a (q i)
      let σ := fun i => selectedScale (s (k i)) a (q i)
      let h := fun i => scaledValue (u (k i)) (fun _ => 1) a (ε i)
      (∀ i, q₀ ≤ q i ∧ (ε i = 1 ∨ ε i = -1) ∧ 0 < σ i ∧
        1/8 ≤ (μ i).real {x | h i x ∈ Icc (1:ℝ) 2}) ∧
      Tendsto σ atTop (𝓝 0) ∧
      (∀ i, (∫ x, h i x ∂μ i) = 0 ∧ (∫ x, (h i x)^2 ∂μ i) = 1/q i) ∧
      (∀ c : ℝ, 0 < c → ∀ i, (∫ x in {x | c < |h i x|}, |h i x| ^ (3/2:ℝ) ∂μ i) ≤
        c ^ (-1/2:ℝ) / q₀) := by
  obtain ⟨k,j,q₀,hk,hq₀,hq⟩ := exists_fixed_amplitude_subsequence τ u hu hI hI₂ h₂ hd hfreq
  let a := amplitude j
  let q := fun i => amplitudeWeight (τ (k i)) (u (k i)) j
  have ha : 0 < a := amplitude_pos j
  have hqp (i : ℕ) : 0 < q i := hq₀.trans_le (hq i)
  choose ε hε hcentral using fun i => exists_sign_central_mass (hu (k i)) (hI₂ (k i)) j (hqp i)
    (m := fun _ => 1) (fun _ _ => rfl)
  let μ := fun i => selectedMeasure (τ (k i)) a (q i)
  let σ := fun i => selectedScale (s (k i)) a (q i)
  let h := fun i => scaledValue (u (k i)) (fun _ => 1) a (ε i)
  have hε₂ (i : ℕ) : (ε i)^2 = 1 := by rcases hε i with he | he <;> rw [he] <;> norm_num
  have hσ i : 0 < σ i := selectedScale_pos (hs _) ha (hqp i)
  have hm (i : ℕ) : (∫ x, (h i x)^2 ∂μ i) = 1/q i := by
    have hw := weighted_squared_selectedMeasure (τ (k i)) (u (k i)) (fun _ => 1)
      ha (hqp i) (hε₂ i)
    change q i * (∫ x, (h i x)^2 ∂μ i) = _ at hw
    simp only [mul_one, h₂] at hw
    exact (eq_div_iff (hqp i).ne').mpr (by rwa [mul_comm])
  refine ⟨k,j,q₀,ε,hk,hq₀, fun i => ⟨hq i,hε i,hσ i,hcentral i⟩, ?_, ?_, ?_⟩
  · have hupper (i : ℕ) : σ i ≤ s (k i)*a^2/q₀ := by
      unfold σ selectedScale
      exact div_le_div_of_nonneg_left (mul_nonneg (hs _).le (sq_nonneg _)) hq₀ (hq i)
    have ht := (((hs₀.comp hk.tendsto_atTop).mul_const (a^2)).div_const q₀)
    simp only [zero_mul, zero_div] at ht
    exact squeeze_zero (fun i => (hσ i).le) hupper ht
  · intro i
    refine ⟨?_,hm i⟩
    change (∫ x, h i x ∂μ i) = 0
    rw [integral_selectedMeasure _ (hqp i)]
    have heq : h i = fun x => (ε i/a) * u (k i) x := by ext x; simp [h, scaledValue]; ring
    rw [heq, integral_const_mul, hmean, mul_zero, mul_zero]
  · intro c hc i
    have hMeas : Measurable (h i) := by
      unfold h scaledValue
      fun_prop
    have hI' : Integrable (fun x => (h i x)^2) (μ i) := by
      suffices hi : Integrable (fun x => (h i x)^2) (τ (k i)) from
        hi.smul_measure ENNReal.ofReal_ne_top
      have heq : (fun x => (h i x)^2) = fun x => ((ε i/a)^2) * (u (k i) x)^2 := by
        ext x
        simp [h, scaledValue]
        ring
      rw [heq]
      exact (hI₂ _).const_mul _
    refine (tailMoment_le_sq hMeas hI' hc).trans ?_
    rw [hm, mul_one_div]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hc.le _) hq₀ (hq i)

end YauGap.Normalization
