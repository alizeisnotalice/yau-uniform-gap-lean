module
public import YauGap.Sampling.LocalKernelIteration

@[expose] public section
namespace YauGap.Sampling
open MeasureTheory Metric Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]
/-- Uniform version: the bound depends only on declared row/column
budgets, a common mass upper bound and dimension, not the measure. -/
theorem local_kernel_finite_source_uniform_iteration
    (n : ℕ) (hn : 0<n) (B M₀ A L : ℝ≥0∞) (hB : B≠∞) (hM : M₀≠∞) (hA : A≠∞) (hL : L≠∞) :
    ∃ C : ℝ≥0∞, C≠∞ ∧ ∀ (μ : Measure X) [IsFiniteMeasure μ] (hMass : μ univ≤M₀)
      (K : X→X→ℝ≥0∞) (hK : Measurable (Function.uncurry K))
      (hrow : ∀ x, (∫⁻ y,K x y ^ localIterationGain n ∂μ) ≤ B)
      (hcol : ∀ y, (∫⁻ x,K x y ^ localIterationGain n ∂μ) ≤ B)
      (F : ℕ→X→ℝ≥0∞)
      (hF : ∀ j, Measurable (F j)),
      (∫⁻ x,F 0 x ∂μ)≤L →
      (∀ j≤n,∀ x,F (j+1) x≤ A+localKernelAction μ K (F j) x) →
      ∀ x,F (n+1) x≤C := by
  let r := localIterationGain n
  let p := localIterationExponent n
  let D : ℕ→ℝ≥0∞ := Nat.rec L (fun j d=>
    (2:ℝ≥0∞)^p (j+1)*(A^p (j+1)*M₀ + B^(p (j+1)/r)*d^(p (j+1)/p j)))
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
      change (2:ℝ≥0∞)^p (j+1)*(A^p (j+1)*M₀ +
        B^(p (j+1)/r)*D j^(p (j+1)/p j))≠∞
      exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq (by norm_num))
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg hq hA) hM,
          ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (div_nonneg hq hr') hB)
            (ENNReal.rpow_ne_top_of_nonneg (div_nonneg hq hp') (ih (Nat.le_of_succ_le hj)))⟩)
  have hpn : 0<p n := by dsimp [p]; rw [localIterationExponent_last]; positivity
  have hr : 0<r := by unfold r localIterationGain; positivity
  refine ⟨A+B^(1/r)*(D n)^(1/p n),ENNReal.add_ne_top.mpr ⟨hA,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hB)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hD n le_rfl))⟩,?_⟩
  intro μ _ hMass K hK hrow hcol F hF hZero hRec x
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
        _≤(2:ℝ≥0∞)^p (j+1)*(A^p (j+1)*M₀+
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

end YauGap.Sampling
