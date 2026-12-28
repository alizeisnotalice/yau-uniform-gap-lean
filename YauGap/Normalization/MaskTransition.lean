module

public import YauGap.Normalization.MaskDerivative
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Normal localization of logarithmic masks under symmetric couplings -/

@[expose] public noncomputable section

open scoped BigOperators MeasureTheory
open Filter Function MeasureTheory Set

namespace YauGap.Normalization

variable {X : Type*} [MeasurableSpace X]

/-- Both marginals and symmetry of the transition measure on the boundary. -/
structure SymmetricCoupling (τ : Measure X) (π : Measure (X × X)) : Prop where
  fst : π.map Prod.fst = τ
  snd : π.map Prod.snd = τ
  swap : π.map Prod.swap = π

def maskSquareSum (L : ℕ) (F : Finset ℤ) (t : ℝ) : ℝ :=
  ∑ j ∈ F, (logarithmicMask L j t)^2

def transitionPair (π : Measure (X × X)) (f g : X → ℝ) : ℝ :=
  ∫ z, f z.1 * g z.2 ∂π

def reflectionPair (τ : Measure X) (π₁ π₂ : Measure (X × X)) (f g : X → ℝ) : ℝ :=
  (∫ x, f x*g x ∂τ) - 4 * transitionPair π₁ f g + 4 * transitionPair π₂ f g

private theorem integrable_of_sq (τ : Measure X) (π : Measure (X × X))
    (hπ : SymmetricCoupling τ π) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf₂ : Integrable (fun x => (f x)^2) τ) (hg₂ : Integrable (fun x => (g x)^2) τ) :
    Integrable (fun z : X × X => f z.1*g z.2) π := by
  have h₁ : Integrable (fun z : X × X => (f z.1)^2) π := by
    rw [← hπ.fst] at hf₂
    exact hf₂.comp_measurable measurable_fst
  have h₂ : Integrable (fun z : X × X => (g z.2)^2) π := by
    rw [← hπ.snd] at hg₂
    exact hg₂.comp_measurable measurable_snd
  apply (h₁.add h₂).mono' ((hf.comp measurable_fst).mul
    (hg.comp measurable_snd)).aestronglyMeasurable
  filter_upwards [] with z
  change ‖f z.1 * g z.2‖ ≤ (f z.1)^2+(g z.2)^2
  rw [Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ (|f z.1|^2 + |g z.2|^2)/2 := by nlinarith only [sq_nonneg (|f z.1|-|g z.2|)]
    _ ≤ _ := by rw [sq_abs,sq_abs]; nlinarith only [sq_nonneg (f z.1), sq_nonneg (g z.2)]

private theorem transitionPair_comm {τ : Measure X} {π : Measure (X × X)}
    (hπ : SymmetricCoupling τ π) {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    transitionPair π f g = transitionPair π g f := by
  unfold transitionPair
  conv_lhs => rw [← hπ.swap]
  have hswap : Measurable (@Prod.swap X X) := measurable_snd.prodMk measurable_fst
  have hm : Measurable (fun z : X × X => f z.1*g z.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  rw [integral_map hswap.aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ (fun z => mul_comm (f z.2) (g z.1))

private theorem integrable_mask_sq {τ : Measure X} {u : X → ℝ} (hu : Measurable u)
    (hu₂ : Integrable (fun x => (u x)^2) τ) {L : ℕ} (hL : 0 < L) (j : ℤ) :
    Integrable (fun x => (u x*logarithmicMask L j (u x))^2) τ := by
  have hm := (logarithmicMask_smooth hL j).continuous.measurable.comp hu
  apply hu₂.mono' ((hu.mul hm).pow_const 2).aestronglyMeasurable
  filter_upwards [] with x
  change ‖(u x*logarithmicMask L j (u x))^2‖ ≤ (u x)^2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀
    (logarithmicMask_range L j (u x)).1 (logarithmicMask_range L j (u x)).2)

private theorem integrable_maskSquareSum_sq {τ : Measure X} {u : X → ℝ} (hu : Measurable u)
    (hu₂ : Integrable (fun x => (u x)^2) τ) {L : ℕ} (hL : 0 < L) (F : Finset ℤ) :
    Integrable (fun x => (u x*maskSquareSum L F (u x))^2) τ := by
  have hS : Measurable (fun x => maskSquareSum L F (u x)) :=
    Finset.measurable_sum _ (fun j _ => ((logarithmicMask_smooth hL j).continuous.measurable.comp hu).pow_const 2)
  apply (hu₂.const_mul ((F.card:ℝ)^2)).mono' ((hu.mul hS).pow_const 2).aestronglyMeasurable
  filter_upwards [] with x
  have hS₀ : 0 ≤ maskSquareSum L F (u x) := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hS₁ : maskSquareSum L F (u x) ≤ F.card := by
    refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) (fun j _ => pow_le_one₀
      (logarithmicMask_range L j (u x)).1 (logarithmicMask_range L j (u x)).2)).trans_eq ?_
    simp
  change ‖(u x*maskSquareSum L F (u x))^2‖ ≤ (F.card:ℝ)^2 * (u x)^2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS₀ hS₁ 2) (sq_nonneg _)).trans_eq (mul_comm _ _)

private theorem transition_mask_bound {τ : Measure X} {π : Measure (X × X)}
    (hπ : SymmetricCoupling τ π) {u : X → ℝ} (hu : Measurable u)
    (hu₂ : Integrable (fun x => (u x)^2) τ) (hunit : (∫ x, (u x)^2 ∂τ) = 1)
    {L : ℕ} (hL : 0 < L) (F : Finset ℤ) {D : ℝ} (hD : 0 ≤ D)
    (hχ : ∀ y, |deriv amplitudeBump y| ≤ D) :
    let m := fun j x => u x * logarithmicMask L j (u x)
    let S := fun x => u x * maskSquareSum L F (u x)
    |(∑ j ∈ F, transitionPair π (m j) (m j)) - transitionPair π S u| ≤
      2*((6*D^2/(Real.log 2)^2)/(L:ℝ)) := by
  classical
  let m := fun j x => u x * logarithmicMask L j (u x)
  let S := fun x => u x * maskSquareSum L F (u x)
  let C := (6*D^2/(Real.log 2)^2)/(L:ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hm (j : ℤ) : Measurable (m j) := hu.mul ((logarithmicMask_smooth hL j).continuous.measurable.comp hu)
  have hS : Measurable S := hu.mul (Finset.measurable_sum _ (fun j _ =>
    ((logarithmicMask_smooth hL j).continuous.measurable.comp hu).pow_const 2))
  have hmi (j : ℤ) := integrable_of_sq τ π hπ (hm j) (hm j)
    (integrable_mask_sq hu hu₂ hL j) (integrable_mask_sq hu hu₂ hL j)
  have hSi := integrable_of_sq τ π hπ hS hu (integrable_maskSquareSum_sq hu hu₂ hL F) hu₂
  have hiS := integrable_of_sq τ π hπ hu hS hu₂ (integrable_maskSquareSum_sq hu hu₂ hL F)
  let A (z : X × X) := ∑ j ∈ F, m j z.1 * m j z.2
  let B (z : X × X) := (S z.1*u z.2 + u z.1*S z.2)/2
  have hAi : Integrable A π := integrable_finsetSum _ fun j _ => hmi j
  have hBi : Integrable B π := (hSi.add hiS).div_const _
  have hB : (∫ z, B z ∂π) = transitionPair π S u := by
    change (∫ z, (S z.1*u z.2 + u z.1*S z.2)/2 ∂π) = _
    rw [integral_div, integral_add hSi hiS]
    change (transitionPair π S u + transitionPair π u S)/2 = _
    rw [transitionPair_comm hπ hu hS]
    ring
  have hpoint (z : X × X) : |A z - B z| ≤ C*((u z.1)^2+(u z.2)^2) := by
    have hidentity : A z - B z = -(u z.1*u z.2) *
        (∑ j ∈ F, (logarithmicMask L j (u z.1) - logarithmicMask L j (u z.2))^2)/2 := by
      dsimp only [A,B,S,maskSquareSum,m]
      simp only [Finset.mul_sum,Finset.sum_mul]
      simp only [← Finset.sum_add_distrib,Finset.sum_div,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hon : 0 ≤ ∑ j ∈ F,
      (logarithmicMask L j (u z.1) - logarithmicMask L j (u z.2))^2 :=
        Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rw [hidentity, abs_div, abs_two, abs_mul, abs_neg, abs_of_nonneg hon]
    apply (div_le_div_of_nonneg_right (logarithmicMask_weighted_difference_bound hL F _ _ hD hχ)
      (by norm_num : (0:ℝ) ≤ 2)).trans
    change C * (u z.1-u z.2)^2/2 ≤ _
    have hs : (u z.1-u z.2)^2/2 ≤ (u z.1)^2 + (u z.2)^2 := by
      nlinarith only [sq_nonneg (u z.1+u z.2)]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hs hC
  have h₁ : Integrable (fun z : X × X => (u z.1)^2) π := by
    rw [← hπ.fst] at hu₂
    exact hu₂.comp_measurable measurable_fst
  have h₂ : Integrable (fun z : X × X => (u z.2)^2) π := by
    rw [← hπ.snd] at hu₂
    exact hu₂.comp_measurable measurable_snd
  have hc₁ : (∫ z : X × X, (u z.1)^2 ∂π) = 1 := by
    rw [← integral_map measurable_fst.aemeasurable (hu.pow_const 2).aestronglyMeasurable, hπ.fst, hunit]
  have hc₂ : (∫ z : X × X, (u z.2)^2 ∂π) = 1 := by
    rw [← integral_map measurable_snd.aemeasurable (hu.pow_const 2).aestronglyMeasurable, hπ.snd, hunit]
  change |(∑ j ∈ F, transitionPair π (m j) (m j)) - transitionPair π S u| ≤ 2*C
  have hA : (∑ j ∈ F, transitionPair π (m j) (m j)) = ∫ z, A z ∂π :=
    (integral_finsetSum F (fun j _ => hmi j)).symm
  rw [hA]
  rw [← hB, ← integral_sub hAi hBi]
  refine (abs_integral_le_integral_abs.trans
    (integral_mono (hAi.sub hBi).abs ((h₁.add h₂).const_mul C) hpoint)).trans_eq ?_
  rw [integral_const_mul, integral_add' h₁ h₂,hc₁,hc₂]
  ring

/-- Square errors of the localized reflection are bounded by the unlocalized
bilinear residual and the explicit (O(1/L)) transition error. -/
theorem reflection_mask_bound {τ : Measure X} {π₁ π₂ : Measure (X × X)}
    (hπ₁ : SymmetricCoupling τ π₁) (hπ₂ : SymmetricCoupling τ π₂) {u : X → ℝ}
    (hu : Measurable u) (hu₂ : Integrable (fun x => (u x)^2) τ)
    (hunit : (∫ x, (u x)^2 ∂τ) = 1) {L : ℕ} (hL : 0 < L) (F : Finset ℤ)
    {D : ℝ} (hD : 0 ≤ D) (hχ : ∀ y, |deriv amplitudeBump y| ≤ D) :
    let m := fun j x => u x * logarithmicMask L j (u x)
    let S := fun x => u x * maskSquareSum L F (u x)
    (∑ j ∈ F, reflectionPair τ π₁ π₂ (m j) (m j)) ≤
      reflectionPair τ π₁ π₂ S u + 16*((6*D^2/(Real.log 2)^2)/(L:ℝ)) := by
  let m := fun j x => u x * logarithmicMask L j (u x)
  let S := fun x => u x * maskSquareSum L F (u x)
  let C := (6*D^2/(Real.log 2)^2)/(L:ℝ)
  have h₁ := transition_mask_bound hπ₁ hu hu₂ hunit hL F hD hχ
  have h₂ := transition_mask_bound hπ₂ hu hu₂ hunit hL F hD hχ
  change |(∑ j ∈ F, transitionPair π₁ (m j) (m j)) - transitionPair π₁ S u| ≤ 2*C at h₁
  change |(∑ j ∈ F, transitionPair π₂ (m j) (m j)) - transitionPair π₂ S u| ≤ 2*C at h₂
  have hmass : (∑ j ∈ F, ∫ x, m j x * m j x ∂τ) = ∫ x, S x*u x ∂τ := by
    rw [← integral_finsetSum F (fun j _ => by
      simp_rw [← sq]; exact integrable_mask_sq hu hu₂ hL j)]
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp only [S,maskSquareSum,m]
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  change (∑ j ∈ F, reflectionPair τ π₁ π₂ (m j) (m j)) ≤
    reflectionPair τ π₁ π₂ S u + 16*C
  simp only [reflectionPair,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hmass]
  linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2]

end YauGap.Normalization
