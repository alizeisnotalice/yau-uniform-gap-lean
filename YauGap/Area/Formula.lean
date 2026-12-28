module

public import YauGap.Area.Linearization
public import YauGap.Area.Partition
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # The area formula for regular parametrizations

On a small neighborhood the image measure and the integral of the Jacobian
agree up to an arbitrarily small multiplicative distortion. A disjoint Borel
partition gives the same comparison globally, including for infinite area. -/

@[expose] public noncomputable section

namespace YauGap.Area

open Filter MeasureTheory Set
open scoped MeasureTheory ENNReal NNReal Topology

variable {n m : ℕ} {U : Set (E n)} {X : E n → E m}

private theorem le_of_dilation_le {a b : ℝ≥0∞} (k : ℕ)
    (h : ∀ K : ℝ≥0, 1 < K → a ≤ (K : ℝ≥0∞)^k * b) : a ≤ b := by
  have hp : Tendsto (fun K : ℝ≥0 => (K : ℝ≥0∞)^k) (𝓝[>] 1) (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.coe_one, one_pow] using
      (((ENNReal.continuous_pow k).comp ENNReal.continuous_coe).tendsto
        (1 : ℝ≥0)).mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ≥0)))
  have ht : Tendsto (fun K : ℝ≥0 => (K : ℝ≥0∞)^k * b) (𝓝[>] 1) (𝓝 b) := by
    simpa only [one_mul] using ENNReal.Tendsto.mul_const (b := b) hp (Or.inl one_ne_zero)
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun K hK => h K hK)

private theorem ofReal_le_mul {u v : ℝ} {K : ℝ≥0} (h : u ≤ (K : ℝ) * v) :
    ENNReal.ofReal u ≤ (K : ℝ≥0∞) * ENNReal.ofReal v := by
  simpa only [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal] using
    ENNReal.ofReal_le_ofReal h

theorem exists_jacobian_neighborhood (h : Regular U X) {x : E n} (hx : x ∈ U)
    {K : ℝ≥0} (hK : 1 < K) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O,
      ENNReal.ofReal (jacobian X y) ≤ (K : ℝ≥0∞) * ENNReal.ofReal (jacobian X x) ∧
      ENNReal.ofReal (jacobian X x) ≤ (K : ℝ≥0∞) * ENNReal.ofReal (jacobian X y) := by
  have hlt : jacobian X x < (K : ℝ) * jacobian X x :=
    lt_mul_of_one_lt_left (jacobian_pos h hx) (by exact_mod_cast hK)
  have hj := (continuousOn_jacobian h).continuousAt (h.1.mem_nhds hx)
  have hk : ContinuousAt (fun y => (K : ℝ) * jacobian X y) x :=
    continuousAt_const.mul hj
  have he := (hj.tendsto.eventually_lt_const hlt).and (hk.tendsto.eventually_const_lt hlt)
  obtain ⟨O, hs, ho, hxo⟩ := mem_nhds_iff.mp he
  exact ⟨O, ho, hxo, fun _ hy =>
    ⟨ofReal_le_mul (hs hy).1.le, ofReal_le_mul (hs hy).2.le⟩⟩

theorem image_area_comparison (h : Regular U X) {S : Set (E n)}
    (hS : MeasurableSet S) (hSU : S ⊆ U) {K : ℝ≥0} (hK : 1 < K) :
    μHE[n] (X '' S) ≤ (K : ℝ≥0∞)^(n+1) * (∫⁻ y in S, ENNReal.ofReal (jacobian X y)) ∧
    (∫⁻ y in S, ENNReal.ofReal (jacobian X y)) ≤ (K : ℝ≥0∞)^(n+1) * μHE[n] (X '' S) := by
  let J := fun y => ENNReal.ofReal (jacobian X y)
  refine image_measure_comparison volume μHE[n] X J hS hSU h.2.2.2 ?_
    ((K : ℝ≥0∞)^(n+1)) ?_
  · intro A hA hAm
    exact hAm.image_of_continuousOn_injOn (h.2.1.continuousOn.mono hA) (h.2.2.2.mono hA)
  intro x hx
  obtain ⟨W, hW, hxW, hWU, hd⟩ := exists_distortion_neighborhood h hx hK
  obtain ⟨O, ho, hxO, hj⟩ := exists_jacobian_neighborhood h hx hK
  refine ⟨W ∩ O, hW.inter ho, ⟨hxW, hxO⟩, ?_⟩
  intro A hA hm
  let D := fderiv ℝ X x
  have hlin : μHE[n] (D '' A) = J x * volume A := linear_image_area X x A
  have harea₁ : μHE[n] (X '' A) ≤ (K : ℝ≥0∞)^n * μHE[n] (D '' A) :=
    area_le_of_dist_le (h.2.2.1 x hx).injOn
      (fun y hy z hz => (hd y (hA hy).1 z (hA hz).1).1)
  have harea₂ : μHE[n] (D '' A) ≤ (K : ℝ≥0∞)^n * μHE[n] (X '' A) :=
    area_le_of_dist_le (h.2.2.2.mono (hA.trans (inter_subset_left.trans hWU)))
      (fun y hy z hz => (hd y (hA hy).1 z (hA hz).1).2)
  have hJ₁ : (∫⁻ y in A, J y) ≤ (K : ℝ≥0∞) * μHE[n] (D '' A) := by
    calc
      _ ≤ ∫⁻ _ in A, (K : ℝ≥0∞) * J x :=
        setLIntegral_mono' hm (fun y hy => (hj y (hA hy).2).1)
      _ = _ := by rw [setLIntegral_const, hlin, mul_assoc]
  have hJ₂ : μHE[n] (D '' A) ≤ (K : ℝ≥0∞) * (∫⁻ y in A, J y) := by
    rw [hlin, ← setLIntegral_const, ← lintegral_const_mul' _ J ENNReal.coe_ne_top]
    exact setLIntegral_mono' hm (fun y hy => (hj y (hA hy).2).2)
  constructor
  · rw [pow_succ, mul_assoc]
    exact harea₁.trans (mul_le_mul_right hJ₂ _)
  · rw [pow_succ', mul_assoc]
    exact hJ₁.trans (mul_le_mul_right harea₂ _)

/-- The exact area formula for a regular chart of arbitrary codimension. -/
theorem image_area (h : Regular U X) {S : Set (E n)}
    (hS : MeasurableSet S) (hSU : S ⊆ U) :
    μHE[n] (X '' S) = ∫⁻ y in S, ENNReal.ofReal (jacobian X y) :=
  le_antisymm
    (le_of_dilation_le (n+1) fun _ hK => (image_area_comparison h hS hSU hK).1)
    (le_of_dilation_le (n+1) fun _ hK => (image_area_comparison h hS hSU hK).2)

end YauGap.Area
