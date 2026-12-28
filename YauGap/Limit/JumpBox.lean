module

public import YauGap.Geometry.ReillyBoxIntegration

/-! # Two-sided integration by parts on a flattened interface -/

@[expose] public noncomputable section

namespace YauGap.Limit

open Set MeasureTheory

variable {n : ℕ}
local notation "X" => (Fin (n + 1) → ℝ)
local notation "e" i => Pi.single i (1 : ℝ)

/-- The two closed halves retain the interface as an upper face of the
minus side and a lower face of the plus side. -/
theorem integral_split_box_divergence {a b : X} (hab : a ≤ b)
    (i : Fin (n + 1)) {c : ℝ} (hac : a i ≤ c) (hcb : c ≤ b i)
    {Fminus Fplus : Fin (n + 1) → X → ℝ}
    (hminus : ∀ j, ∀ x ∈ Icc a (Function.update b i c), ContDiffAt ℝ 1 (Fminus j) x)
    (hplus : ∀ j, ∀ x ∈ Icc (Function.update a i c) b, ContDiffAt ℝ 1 (Fplus j) x)
    (hzminus : ∀ j, ∀ x ∈ Icc a (Function.update b i c),
      x j = a j ∨ x j = b j → Fminus j x = 0)
    (hzplus : ∀ j, ∀ x ∈ Icc (Function.update a i c) b,
      x j = a j ∨ x j = b j → Fplus j x = 0) :
    ((∫ x in Icc a (Function.update b i c), ∑ j, fderiv ℝ (Fminus j) x (e j)) +
      ∫ x in Icc (Function.update a i c) b, ∑ j, fderiv ℝ (Fplus j) x (e j)) =
      (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        Fminus i (i.insertNth c y) - Fplus i (i.insertNth c y)) := by
  classical
  let a' := Function.update a i c
  let b' := Function.update b i c
  have h₁ : a ≤ b' := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa [b'] using hac
    · simpa [b', Function.update_of_ne hj] using hab j
  have h₂ : a' ≤ b := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa [a'] using hcb
    · simpa [a', Function.update_of_ne hj] using hab j
  have hmem {p q : X} {j : Fin (n + 1)} {s : ℝ} (hps : p j ≤ s)
      (hsq : s ≤ q j) {y : Fin n → ℝ} (hy : y ∈ Icc (p ∘ j.succAbove) (q ∘ j.succAbove)) :
      j.insertNth s y ∈ Icc p q := by
    constructor
    · intro k
      refine Fin.succAboveCases j ?_ (fun l => ?_) k
      · simpa using hps
      · simpa using hy.1 l
    · intro k
      refine Fin.succAboveCases j ?_ (fun l => ?_) k
      · simpa using hsq
      · simpa using hy.2 l
  have hderiv {p q : X} {F : X → ℝ} (hF : ∀ x ∈ Icc p q, ContDiffAt ℝ 1 F x)
      (j : Fin (n + 1)) :
      IntegrableOn (fun x => fderiv ℝ F x (e j)) (Icc p q) := by
    apply ContinuousOn.integrableOn_Icc
    intro x hx
    exact (((hF x hx).continuousAt_fderiv (by norm_num)).clm_apply
      continuousAt_const).continuousWithinAt
  have hminusint : ∀ j, IntegrableOn (fun x => fderiv ℝ (Fminus j) x (e j)) (Icc a b') :=
    fun j => hderiv (hminus j) j
  have hplusint : ∀ j, IntegrableOn (fun x => fderiv ℝ (Fplus j) x (e j)) (Icc a' b) :=
    fun j => hderiv (hplus j) j
  change (∫ x in Icc a b', _) + (∫ x in Icc a' b, _) = _
  rw [integral_finsetSum _ (fun j _ => hminusint j), integral_finsetSum _ (fun j _ => hplusint j),
    ← Finset.sum_add_distrib, Finset.sum_eq_single i]
  · have hb'i : b' i = c := by simp [b']
    have ha'i : a' i = c := by simp [a']
    have hb'comp : b' ∘ i.succAbove = b ∘ i.succAbove := by
      funext l
      simp [b']
    have ha'comp : a' ∘ i.succAbove = a ∘ i.succAbove := by
      funext l
      simp [a']
    have hzA : (∫ y in Icc (a ∘ i.succAbove) (b' ∘ i.succAbove),
        Fminus i (i.insertNth (a i) y)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero ?_
      intro y hy
      exact hzminus i _ (hmem le_rfl (h₁ i) hy) (Or.inl (by simp))
    have hzB : (∫ y in Icc (a' ∘ i.succAbove) (b ∘ i.succAbove),
        Fplus i (i.insertNth (b i) y)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero ?_
      intro y hy
      exact hzplus i _ (hmem (h₂ i) le_rfl hy) (Or.inr (by simp))
    rw [Geometry.integral_box_partial_eq_faces h₁ i (hminus i),
      Geometry.integral_box_partial_eq_faces h₂ i (hplus i), hzA, hzB,
      hb'i, ha'i, hb'comp, ha'comp, sub_zero, zero_sub, ← sub_eq_add_neg]
    have htraceminus : ContinuousOn (fun y => Fminus i (i.insertNth c y))
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := by
      intro y hy
      have hy' : y ∈ Icc (a ∘ i.succAbove) (b' ∘ i.succAbove) := by rwa [hb'comp]
      have hx := hmem hac (by rw [hb'i]) hy'
      have hc : Continuous (fun y : Fin n → ℝ => (i.insertNth c y : X)) :=
        (continuous_const (y := c)).finInsertNth i continuous_id
      exact ((hminus i _ hx).continuousAt.comp hc.continuousAt).continuousWithinAt
    have htraceplus : ContinuousOn (fun y => Fplus i (i.insertNth c y))
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := by
      intro y hy
      have hy' : y ∈ Icc (a' ∘ i.succAbove) (b ∘ i.succAbove) := by rwa [ha'comp]
      have hx := hmem (by rw [ha'i]) hcb hy'
      have hc : Continuous (fun y : Fin n → ℝ => (i.insertNth c y : X)) :=
        (continuous_const (y := c)).finInsertNth i continuous_id
      exact ((hplus i _ hx).continuousAt.comp hc.continuousAt).continuousWithinAt
    exact (integral_sub htraceminus.integrableOn_Icc htraceplus.integrableOn_Icc).symm
  · intro j _ hji
    have hbj : b' j = b j := Function.update_of_ne hji _ _
    have haj : a' j = a j := Function.update_of_ne hji _ _
    have hz₁ (s : ℝ) (hs : a j ≤ s) (ht : s ≤ b' j) (he : s = a j ∨ s = b j) :
        (∫ y in Icc (a ∘ j.succAbove) (b' ∘ j.succAbove), Fminus j (j.insertNth s y)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero ?_
      intro y hy
      exact hzminus j _ (hmem hs ht hy) (by simpa using he)
    have hz₂ (s : ℝ) (hs : a' j ≤ s) (ht : s ≤ b j) (he : s = a j ∨ s = b j) :
        (∫ y in Icc (a' ∘ j.succAbove) (b ∘ j.succAbove), Fplus j (j.insertNth s y)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero ?_
      intro y hy
      exact hzplus j _ (hmem hs ht hy) (by simpa using he)
    rw [Geometry.integral_box_partial_eq_faces h₁ j (hminus j),
      Geometry.integral_box_partial_eq_faces h₂ j (hplus j),
      hz₁ _ (h₁ j) le_rfl (Or.inr hbj), hz₁ _ le_rfl (h₁ j) (Or.inl rfl),
      hz₂ _ (h₂ j) le_rfl (Or.inr rfl), hz₂ _ le_rfl (h₂ j) (Or.inl haj)]
    simp
  · simp


/-- The local weak derivative on the flattened interface includes exactly
the difference of the two traces. The coordinate density of a smooth
test vector field is included in `A`. -/
theorem integral_split_box_weakDerivative {a b : X} (hab : a ≤ b)
    (i : Fin (n + 1)) {c : ℝ} (hac : a i ≤ c) (hcb : c ≤ b i)
    {pminus pplus : X → ℝ} {A : Fin (n + 1) → X → ℝ}
    (hminus : ∀ x ∈ Icc a (Function.update b i c), ContDiffAt ℝ 1 pminus x)
    (hplus : ∀ x ∈ Icc (Function.update a i c) b, ContDiffAt ℝ 1 pplus x)
    (hA : ∀ j, ContDiff ℝ 1 (A j))
    (hz : ∀ j, ∀ x ∈ Icc a b, x j = a j ∨ x j = b j → A j x = 0) :
    ((∫ x in Icc a (Function.update b i c), ∑ j,
        (A j x * fderiv ℝ pminus x (e j) + pminus x * fderiv ℝ (A j) x (e j))) +
      ∫ x in Icc (Function.update a i c) b, ∑ j,
        (A j x * fderiv ℝ pplus x (e j) + pplus x * fderiv ℝ (A j) x (e j))) =
      (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        (pminus (i.insertNth c y) - pplus (i.insertNth c y)) * A i (i.insertNth c y)) := by
  have h₁ : Function.update b i c ≤ b := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa using hcb
    · simp [Function.update_of_ne hj]
  have h₂ : a ≤ Function.update a i c := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa using hac
    · simp [Function.update_of_ne hj]
  have hmul (p : X → ℝ) (x : X) (hp : ContDiffAt ℝ 1 p x) (j : Fin (n + 1)) :
      fderiv ℝ (fun y => p y * A j y) x (e j) =
        A j x * fderiv ℝ p x (e j) + p x * fderiv ℝ (A j) x (e j) := by
    change fderiv ℝ (p * A j) x (e j) = _
    simpa only [add_apply, smul_apply, smul_eq_mul, add_comm] using
      congrArg (fun L : X →L[ℝ] ℝ => L (e j))
        (hp.differentiableAt_one.hasFDerivAt.mul
          ((hA j).contDiffAt.differentiableAt_one.hasFDerivAt)).fderiv
  have h := integral_split_box_divergence hab i hac hcb
    (Fminus := fun j x => pminus x * A j x) (Fplus := fun j x => pplus x * A j x)
    (fun j x hx => (hminus x hx).mul (hA j).contDiffAt)
    (fun j x hx => (hplus x hx).mul (hA j).contDiffAt)
    (fun j x hx he => by rw [hz j x ⟨hx.1, hx.2.trans h₁⟩ he, mul_zero])
    (fun j x hx he => by rw [hz j x ⟨h₂.trans hx.1, hx.2⟩ he, mul_zero])
  have hIminus :
      (∫ x in Icc a (Function.update b i c), ∑ j,
        fderiv ℝ (fun y => pminus y * A j y) x (e j)) =
      (∫ x in Icc a (Function.update b i c), ∑ j,
        (A j x * fderiv ℝ pminus x (e j) + pminus x * fderiv ℝ (A j) x (e j))) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    exact Finset.sum_congr rfl (fun j _ => hmul pminus x (hminus x hx) j)
  have hIplus :
      (∫ x in Icc (Function.update a i c) b, ∑ j,
        fderiv ℝ (fun y => pplus y * A j y) x (e j)) =
      (∫ x in Icc (Function.update a i c) b, ∑ j,
        (A j x * fderiv ℝ pplus x (e j) + pplus x * fderiv ℝ (A j) x (e j))) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    exact Finset.sum_congr rfl (fun j _ => hmul pplus x (hplus x hx) j)
  rw [hIminus, hIplus] at h
  simpa only [sub_mul] using h

end YauGap.Limit
