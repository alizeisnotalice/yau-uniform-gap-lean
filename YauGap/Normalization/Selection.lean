module

public import YauGap.Normalization.ScaleExclusion
public import YauGap.Normalization.Mask
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Countable weighted exclusions and diagonal selection of mask widths -/

@[expose] public noncomputable section

open scoped BigOperators ENNReal MeasureTheory Topology
open Filter Function MeasureTheory Set

namespace YauGap.Normalization

def binWeight {ι : Type*} (q : ι → ℝ≥0∞) (S : Set ι) : ℝ≥0∞ :=
  ∑' j : S, q j.1

theorem binWeight_union_le {ι : Type*} (q : ι → ℝ≥0∞) (S T : Set ι) :
    binWeight q (S ∪ T) ≤ binWeight q S + binWeight q T :=
  tsum_union_le q S T

theorem binWeight_iUnion_le {ι κ : Type*} (q : ι → ℝ≥0∞) (S : κ → Set ι) :
    binWeight q (⋃ k, S k) ≤ ∑' k, binWeight q (S k) :=
  tsum_iUnion_le_tsum q S

/-- Weighted Markov selection on a set of amplitudes. -/
theorem binWeight_gt_le {ι : Type*} (q cost : ι → ℝ≥0∞) {b A : ℝ≥0∞}
    (hb : b ≠ 0) (hb' : b ≠ ⊤) (h : (∑' j, q j * cost j) ≤ A*b) :
    binWeight q {j | b < cost j} ≤ A := by
  let B := {j | b < cost j}
  have hB : (binWeight q B)*b ≤ A*b := by
    rw [binWeight, ← ENNReal.tsum_mul_right]
    refine (tsum_le_tsum (fun j : B => mul_le_mul_of_nonneg_left j.2.le zero_le)).trans ?_
    exact (tsum_comp_le_tsum_of_injective (f := fun j : B => (j:ι))
      Subtype.val_injective (fun j => q j * cost j)).trans h
  have he := mul_le_mul_of_nonneg_right hB (show (0:ℝ≥0∞) ≤ b⁻¹ from zero_le)
  rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hb hb', mul_one,mul_one] at he

theorem exists_weighted_bin {ι : Type*} (q : ι → ℝ≥0∞) (hq : (∑' j, q j) = 1)
    (B : Set ι) (hB : binWeight q B < 1) : ∃ j, 0 < q j ∧ j ∉ B := by
  by_contra! h
  have hzero : ∀ j : (Bᶜ : Set ι), q j.1 = 0 := by
    intro j
    by_contra hne
    exact j.2 (h j.1 (pos_iff_ne_zero.mpr hne))
  have hcompl : binWeight q Bᶜ = 0 := by
    unfold binWeight
    exact tsum_eq_zero_iff.mpr hzero
  have huniv : binWeight q univ = 1 := (Equiv.Set.univ ι).tsum_eq q |>.trans hq
  have hsum := binWeight_union_le q B Bᶜ
  rw [union_compl_self,huniv,hcompl,add_zero] at hsum
  exact hB.not_ge hsum

def tailCutoff (k : ℕ) : ℝ := ((2:ℝ)⁻¹)^k

def tailCutoffBound (k : ℕ) : ℝ :=
  (2:ℝ)^(k+4) * (dyadicTailConstant (1/2) * (tailCutoff k)^(-1/2:ℝ))

theorem tailCutoff_pos (k : ℕ) : 0 < tailCutoff k := by unfold tailCutoff; positivity

theorem tailCutoffBound_pos (k : ℕ) : 0 < tailCutoffBound k := by
  unfold tailCutoffBound
  exact mul_pos (by positivity) (mul_pos (dyadicTailConstant_pos (by norm_num))
    (Real.rpow_pos_of_pos (tailCutoff_pos k) _))

theorem exists_tailCutoff_le {c : ℝ} (hc : 0 < c) : ∃ k, tailCutoff k ≤ c := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹)
    (by norm_num : (2:ℝ)⁻¹ < 1)
  obtain ⟨k,hk⟩ := (h.eventually_lt_const hc).exists
  exact ⟨k,hk.le⟩

private theorem countable_tail_geometric :
    (∑' k : ℕ, ENNReal.ofReal (((2:ℝ)^(k+4))⁻¹)) = ENNReal.ofReal (1/8) := by
  have he (k : ℕ) : ((2:ℝ)^(k+4))⁻¹ = (1/16:ℝ)*((2:ℝ)⁻¹)^k := by
    rw [pow_add, mul_inv_rev, inv_pow]
    norm_num
  simp_rw [he, ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/16:ℝ))]
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)),
    tsum_geometric_of_lt_one (by norm_num) (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/16:ℝ))]
  norm_num

/-- Simultaneous tail exclusion costs at most one eighth of the weight. -/
theorem countable_tail_exclusion {ι : Type*} (q : ι → ℝ≥0∞) (U : ℕ → ι → ℝ≥0∞)
    (hU : ∀ k, (∑' j, q j*U k j) ≤
      ENNReal.ofReal (dyadicTailConstant (1/2) * (tailCutoff k)^(-1/2:ℝ))) :
    binWeight q (⋃ k, {j | ENNReal.ofReal (tailCutoffBound k) < U k j}) ≤
      ENNReal.ofReal (1/8) := by
  refine (binWeight_iUnion_le q _).trans ?_
  rw [← countable_tail_geometric]
  apply tsum_le_tsum
  intro k
  have hp := tailCutoffBound_pos k
  apply binWeight_gt_le q (U k) (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
  refine (hU k).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold tailCutoffBound
  field_simp

variable {X : Type*} [MeasurableSpace X]

/-- Countable selection for nonnegative costs with the fixed-width budget.
Choosing the subsequence together with the widths retains the limits. -/
theorem exists_masked_normalization (τ : ℕ → Measure X) [∀ i, IsProbabilityMeasure (τ i)]
    (u : ℕ → X → ℝ) (hu : ∀ i, Measurable (u i))
    (hu₂ : ∀ i, Integrable (fun x => (u i x)^2) (τ i))
    (h₂ : ∀ i, (∫ x, (u i x)^2 ∂τ i) = 1)
    (s : ℕ → ℝ) (hs : ∀ i, 0 < s i)
    (htail : ∀ δ > 0, Tendsto (fun i => scaledSquaredTail (τ i) (u i) (s i) δ) atTop (𝓝 0))
    (cost : ℕ → ℕ → ℤ → ℝ≥0∞) {C : ℝ} (hC : 0 < C)
    (hcost : ∀ L : ℕ, 0 < L → ∀ᶠ i in atTop,
      (∑' j, ENNReal.ofReal (amplitudeWeight (τ i) (u i) j) * cost L i j) ≤
        ENNReal.ofReal (C/(L:ℝ))) :
    ∃ (k L : ℕ → ℕ) (j : ℕ → ℤ) (ε : ℕ → ℝ), StrictMono k ∧ StrictMono L ∧
      (∀ i, 0 < L i) ∧
      let a := fun i => amplitude (j i)
      let q := fun i => amplitudeWeight (τ (k i)) (u (k i)) (j i)
      let μ := fun i => selectedMeasure (τ (k i)) (a i) (q i)
      let σ := fun i => selectedScale (s (k i)) (a i) (q i)
      let h := fun i => scaledValue (u (k i))
        (fun x => logarithmicMask (L i) (j i) (u (k i) x)) (a i) (ε i)
      (∀ i, 0 < q i ∧ (ε i = 1 ∨ ε i = -1) ∧ 0 < σ i ∧
        1/8 ≤ (μ i).real {x | h i x ∈ Icc (1:ℝ) 2}) ∧
      Tendsto (fun i => σ i * (2:ℝ)^(5*L i)) atTop (𝓝 0) ∧
      Tendsto (fun i => σ i) atTop (𝓝 0) ∧
      Tendsto (fun i => cost (L i) (k i) (j i)) atTop (𝓝 0) ∧
      (∀ c : ℝ, 0 < c → ∃ Cc : ℝ, 0 < Cc ∧
        ∀ i, (∫ x in {x | c < |h i x|}, |h i x| ^ (3/2:ℝ) ∂μ i) ≤ Cc) := by
  classical
  let L (i : ℕ) := i + 8
  have hL (i : ℕ) : 0 < L i := by dsimp [L]; omega
  let α (i : ℕ) := (1:ℝ)/(L i:ℝ)
  let b (i : ℕ) := 8*C/(L i:ℝ)
  let e (i : ℕ) := α i/(2:ℝ)^(5*L i)
  have hα (i : ℕ) : 0 < α i := by dsimp [α]; positivity [hL i]
  have hb (i : ℕ) : 0 < b i := by dsimp [b]; positivity [hL i,hC]
  have he (i : ℕ) : 0 < e i := by dsimp [e]; positivity [hα i]
  let q (i : ℕ) (j : ℤ) := amplitudeWeight (τ i) (u i) j
  let Q (i : ℕ) (j : ℤ) := ENNReal.ofReal (q i j)
  have hQ (i : ℕ) : (∑' j, Q i j) = 1 := by
    have h := hasSum_amplitudeWeight (hu i) (hu₂ i)
    unfold Q q
    rw [← ENNReal.ofReal_tsum_of_nonneg (amplitudeWeight_nonneg _ _) h.summable,
      h.tsum_eq,h₂,ENNReal.ofReal_one]
  have hlarge (i : ℕ) : ∀ᶠ l in atTop,
      binWeight (Q l) (largeScaleBands (τ l) (u l) (s l) (e i)) ≤ ENNReal.ofReal (1/8) :=
    ENNReal.tendsto_nhds_zero.mp (tendsto_largeScaleBands_weight hs hu hu₂ htail (he i))
      _ (ENNReal.ofReal_pos.mpr (by norm_num))
  obtain ⟨k,hk,hsel⟩ := extraction_forall_of_eventually
    (fun i => (hlarge i).and (hcost (L i) (hL i)))
  let m (i : ℕ) (j : ℤ) (x : X) := logarithmicMask (L i) j (u (k i) x)
  let U (i p : ℕ) (j : ℤ) := amplitudeTail (selectedMeasure (τ (k i)) (amplitude j) (q (k i) j))
    (scaledValue (u (k i)) (m i j) (amplitude j) 1) (tailCutoff p)
  have hU (i p : ℕ) : (∑' j, Q (k i) j * U i p j) ≤
      ENNReal.ofReal (dyadicTailConstant (1/2) * (tailCutoff p)^(-1/2:ℝ)) :=
    weighted_amplitudeTail_le (τ (k i)) _ (hu _) (hu₂ _) (h₂ _) (m i)
      (fun j => (logarithmicMask_smooth (hL i) j).continuous.measurable.comp (hu _))
      (fun _ _ => logarithmicMask_range ..) (fun _ => 1) (fun _ => Or.inl rfl) (tailCutoff_pos p)
  let D (i : ℕ) := ⋃ p, {j | ENNReal.ofReal (tailCutoffBound p) < U i p j}
  let A (i : ℕ) := largeScaleBands (τ (k i)) (u (k i)) (s (k i)) (e i)
  let B (i : ℕ) := {j | ENNReal.ofReal (b i) < cost (L i) (k i) j}
  have hD (i : ℕ) : binWeight (Q (k i)) (D i) ≤ ENNReal.ofReal (1/8) :=
    countable_tail_exclusion _ _ (hU i)
  have hB (i : ℕ) : binWeight (Q (k i)) (B i) ≤ ENNReal.ofReal (1/8) := by
    refine binWeight_gt_le _ _ (ENNReal.ofReal_pos.mpr (hb i)).ne' ENNReal.ofReal_ne_top ?_
    refine (hsel i).2.trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/8:ℝ))]
    congr 1
    dsimp [b]
    ring
  have hbad (i : ℕ) : binWeight (Q (k i)) (D i ∪ (A i ∪ B i)) < 1 := by
    refine ((binWeight_union_le _ _ _).trans
      (add_le_add (hD i) ((binWeight_union_le _ _ _).trans (add_le_add (hsel i).1 (hB i))))).trans_lt ?_
    norm_num [← ENNReal.ofReal_add]
  choose j hj hgood using fun i => exists_weighted_bin _ (hQ (k i)) _ (hbad i)
  have hq (i : ℕ) : 0 < q (k i) (j i) := ENNReal.ofReal_pos.mp (hj i)
  have hσ (i : ℕ) : selectedScale (s (k i)) (amplitude (j i)) (q (k i) (j i)) ≤ e i := by
    apply le_of_not_gt
    intro hi
    exact hgood i (Or.inr (Or.inl ⟨hq i,hi⟩))
  have hcost' (i : ℕ) : cost (L i) (k i) (j i) ≤ ENNReal.ofReal (b i) :=
    le_of_not_gt (fun hi => hgood i (Or.inr (Or.inr hi)))
  have hT (i p : ℕ) : U i p (j i) ≤ ENNReal.ofReal (tailCutoffBound p) :=
    le_of_not_gt (fun hi => hgood i (Or.inl (mem_iUnion.mpr ⟨p,hi⟩)))
  choose ε hε hcentral using fun i => exists_sign_central_mass (hu (k i)) (hu₂ (k i)) (j i) (hq i)
    (m := m i (j i)) (fun _ hx => logarithmicMask_one_on_band (hL i) hx)
  let a i := amplitude (j i)
  let μ i := selectedMeasure (τ (k i)) (a i) (q (k i) (j i))
  let σ i := selectedScale (s (k i)) (a i) (q (k i) (j i))
  let h i := scaledValue (u (k i)) (m i (j i)) (a i) (ε i)
  have hσp (i : ℕ) : 0 < σ i := selectedScale_pos (hs _) (amplitude_pos _) (hq i)
  have hLt : Tendsto (fun i => (L i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 8)
  have hαt : Tendsto α atTop (𝓝 0) := by simpa [α,Function.comp_def] using tendsto_inv_atTop_zero.comp hLt
  have hσ₁ (i : ℕ) : σ i * (2:ℝ)^(5*L i) ≤ α i :=
    (le_div_iff₀ (by positivity : 0 < (2:ℝ)^(5*L i))).mp (hσ i)
  have hσ₂ (i : ℕ) : σ i ≤ α i :=
    (le_mul_of_one_le_right (hσp i).le (one_le_pow₀ (by norm_num))).trans (hσ₁ i)
  have hbt : Tendsto b atTop (𝓝 0) := by
    simpa [b,div_eq_mul_inv,Function.comp_def] using (tendsto_inv_atTop_zero.comp hLt).const_mul (8*C)
  refine ⟨k,L,j,ε,hk,(fun _ _ hh => Nat.add_lt_add_right hh 8),hL,
    fun i => ⟨hq i,hε i,hσp i,hcentral i⟩, ?_,?_,?_,?_⟩
  · exact squeeze_zero (fun i => mul_nonneg (hσp i).le (by positivity)) hσ₁ hαt
  · exact squeeze_zero (fun i => (hσp i).le) hσ₂ hαt
  · apply ENNReal.tendsto_nhds_zero.mpr
    intro d hd
    have hbb := (by simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hbt :
      Tendsto (fun i => ENNReal.ofReal (b i)) atTop (𝓝 0))
    exact (ENNReal.tendsto_nhds_zero.mp hbb d hd).mono (fun i hi => (hcost' i).trans hi)
  · intro c hc
    obtain ⟨p,hp⟩ := exists_tailCutoff_le hc
    refine ⟨tailCutoffBound p,tailCutoffBound_pos p,fun i => ?_⟩
    apply integral_amplitudeTail_le _ (tailCutoffBound_pos p).le
    refine (amplitudeTail_anti (μ i) (h i) hp).trans ?_
    have hab (x : X) : |h i x| =
        |scaledValue (u (k i)) (m i (j i)) (a i) 1 x| := by
      dsimp [h,scaledValue]
      rcases hε i with he | he <;> simp [he,abs_mul]
    change amplitudeTail (μ i) (h i) (tailCutoff p) ≤ _
    simp only [amplitudeTail,hab]
    exact hT i p

end YauGap.Normalization
