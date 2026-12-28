module

public import YauGap.Limit.JumpChart
public import YauGap.Limit.JumpProduct
public import YauGap.Geometry.ReillyFaceGeometry

/-! # The local rank-one jump from the two chart traces -/

@[expose] public noncomputable section

namespace YauGap.Limit

open Filter MeasureTheory Set
open YauGap.Geometry
open scoped ContDiff InnerProductSpace

variable {n m : ℕ}
local notation "P" => (Fin (n + 1) → ℝ)
local notation "Y" => LocalModel (n + 1)
local notation "Z" => LocalModel m

/-- The coordinate presentation of the actual induced interface measure.
The left side is the product rule on both chambers, and its common-face
term is the charge times the square of the normal component of the
tested tangent field. -/
theorem integral_chart_rank_one_jump {a b : P} (hab : a ≤ b)
    (i : Fin (n + 1)) {c : ℝ} (hac : a i ≤ c) (hcb : c ≤ b i)
    {X : Y → Z} {U : Y → Y} {pminus pplus φ : Y → ℝ} {Q : LocalModel n → ℝ}
    (hX : ∀ z ∈ Icc a b, ContDiffAt ℝ 2 X (WithLp.toLp 2 z))
    (himm : ∀ z ∈ Icc a b, Function.Injective (fderiv ℝ X (WithLp.toLp 2 z)))
    (hU : ∀ z ∈ Icc a b, ContDiffAt ℝ 1 U (WithLp.toLp 2 z))
    (hminus : ∀ z ∈ Icc a (Function.update b i c), ContDiffAt ℝ 1 pminus (WithLp.toLp 2 z))
    (hplus : ∀ z ∈ Icc (Function.update a i c) b, ContDiffAt ℝ 1 pplus (WithLp.toLp 2 z))
    (hφ : ContDiff ℝ 1 φ)
    (hzero : ∀ j, ∀ z ∈ Icc a b, z j = a j ∨ z j = b j → φ (WithLp.toLp 2 z) = 0)
    (hjump : ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      let z := coordinateFaceLift i c (WithLp.toLp 2 y)
      pminus z - pplus z = Q (WithLp.toLp 2 y) *
        ⟪fderiv ℝ X z (U z), chartUpperFaceNormal X z i⟫_ℝ) :
    (let W := fun x => fderiv ℝ X x (U x)
     let B := fun p (x : Y) =>
       φ x * fderiv ℝ p x (U x) +
         p x * (fderiv ℝ φ x (U x) + φ x * chartDivergence X W x)
     (∫ z in Icc a (Function.update b i c),
       Area.jacobian X (WithLp.toLp 2 z) * B pminus (WithLp.toLp 2 z)) +
     ∫ z in Icc (Function.update a i c) b,
       Area.jacobian X (WithLp.toLp 2 z) * B pplus (WithLp.toLp 2 z)) =
    (∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      let z := coordinateFaceLift i c (WithLp.toLp 2 y)
      Area.jacobian (X ∘ coordinateFaceLift i c) (WithLp.toLp 2 y) *
        Q (WithLp.toLp 2 y) * φ z *
          ⟪fderiv ℝ X z (U z), chartUpperFaceNormal X z i⟫_ℝ ^ 2) := by
  let ψ (z : P) := WithLp.toLp 2 z
  let W (x : Y) := fderiv ℝ X x (U x)
  let B (p : Y → ℝ) (x : Y) := φ x * fderiv ℝ p x (U x) +
    p x * (fderiv ℝ φ x (U x) + φ x * chartDivergence X W x)
  let F := coordinateFaceLift i c
  let S := Icc a (Function.update b i c)
  let T := Icc (Function.update a i c) b
  have h₁ : Function.update b i c ≤ b := by
    intro j
    by_cases h : j = i
    · subst j; simpa using hcb
    · simp [Function.update_of_ne h]
  have h₂ : a ≤ Function.update a i c := by
    intro j
    by_cases h : j = i
    · subst j; simpa using hac
    · simp [Function.update_of_ne h]
  have hS : S ⊆ Icc a b := fun _ h => ⟨h.1, h.2.trans h₁⟩
  have hT : T ⊆ Icc a b := fun _ h => ⟨h₂.trans h.1, h.2⟩
  let V (p : Y → ℝ) (x : Y) := (p x * φ x) • U x
  have hV {p : Y → ℝ} {z : P} (hz : z ∈ Icc a b)
      (hp : ContDiffAt ℝ 1 p (ψ z)) : ContDiffAt ℝ 1 (V p) (ψ z) :=
    (hp.mul hφ.contDiffAt).smul (hU z hz)
  have hz {p : Y → ℝ} {z : P} (hz : z ∈ Icc a b) (j : Fin (n + 1))
      (he : z j = a j ∨ z j = b j) : V p (ψ z) j = 0 := by
    have he' : φ (ψ z) = 0 := hzero j z hz he
    simp [V, he']
  have hDiv {p : Y → ℝ} {z : P} (hz : z ∈ Icc a b)
      (hp : ContDiffAt ℝ 1 p (ψ z)) :
      chartDivergence X (fun x => fderiv ℝ X x (V p x)) (ψ z) = B p (ψ z) := by
    have hW : DifferentiableAt ℝ W (ψ z) :=
      (((hX z hz).fderiv_right (m := 1) (by norm_num)).clm_apply
        (hU z hz)).differentiableAt_one
    have heq : (fun x => fderiv ℝ X x (V p x)) = fun x => (p x * φ x) • W x := by
      funext x
      exact map_smul (fderiv ℝ X x) _ _
    rw [heq, chartDivergence_covector_test (x := ψ z) (himm z hz) hW hp.differentiableAt_one
      (hφ.differentiable_one _) (U (ψ z)) rfl (R := fderiv ℝ p (ψ z) (U (ψ z))) (Γ := 0)
      (by rw [add_zero])]
    simp [B, mul_comm]
  have h := integral_chart_split_box_divergence hab i hac hcb
    (Uminus := V pminus) (Uplus := V pplus) hX himm
    (fun z hz₁ => hV (hS hz₁) (hminus z hz₁)) (fun z hz₂ => hV (hT hz₂) (hplus z hz₂))
    (fun j z hz₁ he => hz (hS hz₁) j he) (fun j z hz₂ he => hz (hT hz₂) j he)
  have hDminus :
      (∫ z in S, Area.jacobian X (ψ z) * chartDivergence X
        (fun x => fderiv ℝ X x (V pminus x)) (ψ z)) =
      (∫ z in S, Area.jacobian X (ψ z) * B pminus (ψ z)) :=
    setIntegral_congr_fun measurableSet_Icc fun z hz₁ =>
      congrArg (_ * ·) (hDiv (hS hz₁) (hminus z hz₁))
  have hDplus :
      (∫ z in T, Area.jacobian X (ψ z) * chartDivergence X
        (fun x => fderiv ℝ X x (V pplus x)) (ψ z)) =
      (∫ z in T, Area.jacobian X (ψ z) * B pplus (ψ z)) :=
    setIntegral_congr_fun measurableSet_Icc fun z hz₂ =>
      congrArg (_ * ·) (hDiv (hT hz₂) (hplus z hz₂))
  change (∫ z in S, Area.jacobian X (ψ z) * chartDivergence X
      (fun x => fderiv ℝ X x (V pminus x)) (ψ z)) +
    (∫ z in T, Area.jacobian X (ψ z) * chartDivergence X
      (fun x => fderiv ℝ X x (V pplus x)) (ψ z)) = _ at h
  change (∫ z in S, Area.jacobian X (ψ z) * B pminus (ψ z)) +
    (∫ z in T, Area.jacobian X (ψ z) * B pplus (ψ z)) = _
  rw [hDminus, hDplus] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  let w := F (WithLp.toLp 2 y)
  have hw : w = ψ (i.insertNth c y) := coordinateFaceLift_eq_insertNth _ _ _
  have hwmem : i.insertNth c y ∈ Icc a b := by
    constructor
    · intro j
      refine Fin.succAboveCases i ?_ (fun k => ?_) j
      · simpa using hac
      · simpa using hy.1 k
    · intro j
      refine Fin.succAboveCases i ?_ (fun k => ?_) j
      · simpa using hcb
      · simpa using hy.2 k
  have hDf : DifferentiableAt ℝ X w := by
    rw [hw]
    exact (hX _ hwmem).differentiableAt (by norm_num)
  have hImf : Function.Injective (fderiv ℝ X w) := by
    rw [hw]
    exact himm _ hwmem
  let γ := ⟪W w, chartUpperFaceNormal X w i⟫_ℝ
  have hFlux : γ * Area.jacobian (X ∘ F) (WithLp.toLp 2 y) =
      U w i * Area.jacobian X w :=
    chartUpperFaceNormal_fluxDensity hDf hImf _
  have hj : pminus w - pplus w = Q (WithLp.toLp 2 y) * γ := hjump y hy
  change Area.jacobian X (ψ (i.insertNth c y)) *
      (V pminus (ψ (i.insertNth c y)) i - V pplus (ψ (i.insertNth c y)) i) =
    Area.jacobian (X ∘ F) (WithLp.toLp 2 y) * Q (WithLp.toLp 2 y) * φ w * γ ^ 2
  rw [← hw]
  calc
    _ = (pminus w - pplus w) * φ w * (U w i * Area.jacobian X w) := by
      simp only [V, PiLp.smul_apply, smul_eq_mul]
      ring
    _ = _ := by rw [← hFlux, hj]; ring

end YauGap.Limit
