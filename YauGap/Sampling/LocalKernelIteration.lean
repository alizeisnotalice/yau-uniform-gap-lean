module

public import YauGap.Sampling.LocalKernelYoung
public import YauGap.Sampling.LocalRieszPower

@[expose] public section

namespace YauGap.Sampling

open MeasureTheory Metric Set
open scoped ENNReal

noncomputable def localIterationExponent (n k : ℕ) : ℝ :=
  ((n:ℝ)+1)/((n:ℝ)+1-k)

noncomputable def localIterationGain (n : ℕ) : ℝ :=
  ((n:ℝ)+1)/n

theorem localIterationExponent_zero (n : ℕ) : localIterationExponent n 0=1 := by
  unfold localIterationExponent
  rw [Nat.cast_zero,sub_zero,div_self (by positivity)]

theorem localIterationExponent_last (n : ℕ) : localIterationExponent n n=(n:ℝ)+1 := by
  unfold localIterationExponent
  rw [show (n:ℝ)+1-n=1 by ring,div_one]

theorem localIterationExponent_step {n k : ℕ} (hn : 0<n) (hk : k<n) :
    let p:=localIterationExponent n k
    let q:=localIterationExponent n (k+1)
    let r:=localIterationGain n
    1≤p ∧ 1≤r ∧ p≤q ∧ r≤q ∧ 1+1/q=1/p+1/r := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hk0 : (k:ℝ)<n := by exact_mod_cast hk
  have hkp : (0:ℝ)≤k := Nat.cast_nonneg k
  have hD : 0<(n:ℝ)+1-k := by linarith
  have hD' : 0<(n:ℝ)+1-((k+1:ℕ):ℝ) := by push_cast;linarith
  unfold localIterationExponent localIterationGain
  dsimp only
  refine ⟨(le_div_iff₀ hD).2 (by linarith),(le_div_iff₀ hn0).2 (by linarith),
    div_le_div_of_nonneg_left (by positivity) hD' (by push_cast;linarith),
    div_le_div_of_nonneg_left (by positivity) hD' (by push_cast;linarith),?_⟩
  field_simp
  push_cast
  ring

theorem localIterationGain_conjugate_last {n : ℕ} (hn : 0<n) :
    1/localIterationGain n+1/localIterationExponent n n=1 := by
  rw [localIterationExponent_last,localIterationGain]
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  field_simp

variable {X : Type*} [MeasurableSpace X]

/-- A finite source term at each iteration retains the gain. The constants
depend only on the two row/column budgets, the number of iterates, the
initial actual L1 budget and the finite measure involved. -/
theorem local_kernel_finite_source_iteration
    (μ : Measure X) [IsFiniteMeasure μ] (n : ℕ) (hn : 0<n)
    (K : X→X→ℝ≥0∞) (hK : Measurable (Function.uncurry K))
    (B : ℝ≥0∞) (hB : B≠∞)
    (hrow : ∀ x, (∫⁻ y,K x y ^ localIterationGain n ∂μ) ≤ B)
    (hcol : ∀ y, (∫⁻ x,K x y ^ localIterationGain n ∂μ) ≤ B)
    (A L : ℝ≥0∞) (hA : A≠∞) (hL : L≠∞) :
    ∃ C : ℝ≥0∞, C≠∞ ∧ ∀ (F : ℕ→X→ℝ≥0∞)
      (hF : ∀ j, Measurable (F j)),
      (∫⁻ x,F 0 x ∂μ)≤L →
      (∀ j≤n,∀ x,F (j+1) x≤ A+localKernelAction μ K (F j) x) →
      ∀ x,F (n+1) x≤C := by
  let r := localIterationGain n
  let p := localIterationExponent n
  let D : ℕ→ℝ≥0∞ := Nat.rec L (fun j d=>
    (2:ℝ≥0∞)^p (j+1)*(A^p (j+1)*μ univ + B^(p (j+1)/r)*d^(p (j+1)/p j)))
  have hD : ∀ j≤n,D j≠∞ := by
    intro j
    induction j with
    | zero => exact fun _=>hL
    | succ j ih =>
      intro hj
      obtain ⟨hp,hr,hnq,_,_⟩:=localIterationExponent_step hn (Nat.lt_of_succ_le hj)
      have hp' : 0≤p j := le_trans zero_le_one hp
      have hq : 0≤p (j+1) := hp'.trans hnq
      have hr' : 0≤r := le_trans zero_le_one hr
      change (2:ℝ≥0∞)^p (j+1)*(A^p (j+1)*μ univ +
        B^(p (j+1)/r)*D j^(p (j+1)/p j))≠∞
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq (by norm_num))
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg hq hA) (measure_ne_top _ _),
          ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (div_nonneg hq hr') hB)
            (ENNReal.rpow_ne_top_of_nonneg (div_nonneg hq hp') (ih (Nat.le_of_succ_le hj)))⟩)
  have hpn : 0<p n := by dsimp [p]; rw [localIterationExponent_last]; positivity
  have hr : 0<r := by unfold r localIterationGain; positivity
  refine ⟨A+B^(1/r)*(D n)^(1/p n),ENNReal.add_ne_top.mpr ⟨hA,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hB)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hD n le_rfl))⟩,?_⟩
  intro F hF hZero hRec x
  have hE : ∀ j≤n,(∫⁻ x,F j x^p j ∂μ)≤D j := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa only [p,localIterationExponent_zero,ENNReal.rpow_one,D,Nat.rec_zero] using hZero
    | succ j ih =>
      intro hj
      obtain ⟨hp,hr0,hpq,hrq,hrel⟩:=localIterationExponent_step hn (Nat.lt_of_succ_le hj)
      have hq : 0≤p (j+1) := (zero_le_one.trans hp).trans hpq
      have hStep := local_kernel_young_gain μ hp hr0 hpq hrq hrel K hK B hrow hcol (F j) (hF j)
      have hMeas := measurable_localKernelAction μ K hK (F j) (hF j)
      calc
        _≤∫⁻ x,(A+localKernelAction μ K (F j) x)^p (j+1) ∂μ :=
          lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hRec j (Nat.le_of_succ_le hj) x) hq)
        _≤∫⁻ x,(2:ℝ≥0∞)^p (j+1)*(A^p (j+1)+(localKernelAction μ K (F j) x)^p (j+1)) ∂μ :=
          lintegral_mono (fun x=>ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hq)
        _=(2:ℝ≥0∞)^p (j+1)*(A^p (j+1)*μ univ+
          ∫⁻ x,(localKernelAction μ K (F j) x)^p (j+1) ∂μ) := by
          have hm : Measurable (fun x=>A^p (j+1)+(localKernelAction μ K (F j) x)^p (j+1)) :=
            measurable_const.add (local_measurable_rpow hMeas _)
          rw [lintegral_const_mul _ hm,lintegral_add_left measurable_const,lintegral_const]
        _≤(2:ℝ≥0∞)^p (j+1)*(A^p (j+1)*μ univ+
          B^(p (j+1)/r)*(D j)^(p (j+1)/p j)) := by
          gcongr
          exact hStep.trans (ENNReal.rpow_le_rpow (ih (Nat.le_of_succ_le hj))
            (div_nonneg hq (zero_le_one.trans hp)) |> fun h=>mul_le_mul_right h _)
        _=D (j+1) := rfl
  calc
    _≤A+localKernelAction μ K (F n) x := hRec n le_rfl x
    _≤A+B^(1/r)*(∫⁻ y,F n y^p n ∂μ)^(1/p n) := by
      gcongr
      exact local_kernel_conjugate_bound μ hpn hr (localIterationGain_conjugate_last hn)
        K hK B hrow (F n) (hF n) x
    _≤_ := by gcongr; exact hE n le_rfl

variable [PseudoMetricSpace X] [SecondCountableTopology X] [BorelSpace X]

/-- Exactly n+1 integrals with the actual order-one potential against
an arbitrary finite n-growth measure yield a pointwise bound. -/
theorem local_inverse_power_iteration (μ : Measure X) [IsFiniteMeasure μ]
    (n : ℕ) (hn : 0<n) {R C : ℝ} (hR : 0<R) (hC : 0≤C)
    (hGrowth : ∀ x : X,∀ s : ℝ,0<s → s≤2*R → μ (ball x s)≤ENNReal.ofReal (C*s^n))
    (A L : ℝ≥0∞) (hA : A≠∞) (hL : L≠∞) :
    ∃ C' : ℝ≥0∞, C'≠∞ ∧ ∀ (F : ℕ→X→ℝ≥0∞)
      (hF : ∀ j, Measurable (F j)),
      (∫⁻ x,F 0 x ∂μ)≤L →
      (∀ j≤n,∀ x,F (j+1) x≤A+localKernelAction μ (localInversePower ((n:ℝ)-1) R) (F j) x) →
      ∀ x,F (n+1) x≤C' := by
  let r := localIterationGain n
  have hn0 : (0:ℝ)<n := by exact_mod_cast hn
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hr : 0<r := by unfold r localIterationGain; positivity
  have ha : 0≤((n:ℝ)-1)*r := mul_nonneg (sub_nonneg.mpr hn1) hr.le
  have han : ((n:ℝ)-1)*r<n := by
    dsimp [r,localIterationGain]
    rw [←mul_div_assoc,div_lt_iff₀ hn0]
    nlinarith
  obtain ⟨B,hB,hbd⟩:=localInversePower_integral_uniform μ n ha han hR hC hGrowth
  have hRow (x : X) :
      (∫⁻ y,localInversePower ((n:ℝ)-1) R x y ^ r ∂μ)≤B := by
    simp_rw [localInversePower_rpow hr]
    exact hbd x
  have hCol (y : X) :
      (∫⁻ x,localInversePower ((n:ℝ)-1) R x y ^ r ∂μ)≤B := by
    simp_rw [localInversePower_symm ((n:ℝ)-1) R _ y]
    exact hRow y
  exact local_kernel_finite_source_iteration μ n hn _
    (measurable_localInversePower ((n:ℝ)-1) R) B hB hRow hCol A L hA hL

end YauGap.Sampling
