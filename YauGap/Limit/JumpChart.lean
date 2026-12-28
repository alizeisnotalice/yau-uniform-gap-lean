module

public import YauGap.Limit.JumpBox
public import YauGap.Geometry.ReillyChartDivergence

/-! # The signed interface flux in a regular flattened chart -/

@[expose] public noncomputable section

namespace YauGap.Limit

open MeasureTheory Set Filter Function
open YauGap.Geometry
open scoped BigOperators

variable {n m : ℕ}

/-- The two chart divergences leave the signed flux on the common face.
The Jacobian is the induced chart volume density even in positive
codimension. Fields only need to vanish on the corresponding outer
faces, so the common face need not carry zero surface mass. -/
theorem integral_chart_split_box_divergence {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    (i : Fin (n + 1)) {c : ℝ} (hac : a i ≤ c) (hcb : c ≤ b i)
    {X : LocalModel (n + 1) → LocalModel m}
    {Uminus Uplus : LocalModel (n + 1) → LocalModel (n + 1)}
    (hX : ∀ z ∈ Icc a b, ContDiffAt ℝ 2 X (WithLp.toLp 2 z))
    (himm : ∀ z ∈ Icc a b, Injective (fderiv ℝ X (WithLp.toLp 2 z)))
    (hminus : ∀ z ∈ Icc a (Function.update b i c), ContDiffAt ℝ 1 Uminus (WithLp.toLp 2 z))
    (hplus : ∀ z ∈ Icc (Function.update a i c) b, ContDiffAt ℝ 1 Uplus (WithLp.toLp 2 z))
    (hzminus : ∀ j, ∀ z ∈ Icc a (Function.update b i c),
      z j = a j ∨ z j = b j → Uminus (WithLp.toLp 2 z) j = 0)
    (hzplus : ∀ j, ∀ z ∈ Icc (Function.update a i c) b,
      z j = a j ∨ z j = b j → Uplus (WithLp.toLp 2 z) j = 0) :
    ((∫ z in Icc a (Function.update b i c), Area.jacobian X (WithLp.toLp 2 z) *
      chartDivergence X (fun x => fderiv ℝ X x (Uminus x)) (WithLp.toLp 2 z)) +
      ∫ z in Icc (Function.update a i c) b, Area.jacobian X (WithLp.toLp 2 z) *
        chartDivergence X (fun x => fderiv ℝ X x (Uplus x)) (WithLp.toLp 2 z)) =
      ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        Area.jacobian X (WithLp.toLp 2 (i.insertNth c y)) *
          (Uminus (WithLp.toLp 2 (i.insertNth c y)) i - Uplus (WithLp.toLp 2 (i.insertNth c y)) i) := by
  let ψ := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
  let a' := Function.update a i c
  let b' := Function.update b i c
  let G (U : LocalModel (n + 1) → LocalModel (n + 1)) (j : Fin (n + 1))
      (z : Fin (n + 1) → ℝ) := Area.jacobian X (ψ z) * U (ψ z) j
  have aux₁ : b' ≤ b := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa [b'] using hcb
    · simp [b', Function.update_of_ne hj]
  have aux₂ : a ≤ a' := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa [a'] using hac
    · simp [a', Function.update_of_ne hj]
  have hsub₁ : Icc a b' ⊆ Icc a b := fun _ h => ⟨h.1, h.2.trans aux₁⟩
  have hsub₂ : Icc a' b ⊆ Icc a b := fun _ h => ⟨aux₂.trans h.1, h.2⟩
  have hG (U : LocalModel (n + 1) → LocalModel (n + 1)) (j : Fin (n + 1))
      (z : Fin (n + 1) → ℝ) (hz : z ∈ Icc a b) (hU : ContDiffAt ℝ 1 U (ψ z)) :
      ContDiffAt ℝ 1 (G U j) z := by
    have hV := (contDiffAt_chartJacobian (hX z hz) (himm z hz)).smul hU
    change ContDiffAt ℝ 1 ((EuclideanSpace.proj (𝕜 := ℝ) j) ∘
      (fun x => Area.jacobian X x • U x) ∘ ψ) z
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp z
      (hV.comp z ψ.toContinuousLinearMap.contDiff.contDiffAt)
  have hD (U : LocalModel (n + 1) → LocalModel (n + 1))
      (z : Fin (n + 1) → ℝ) (hz : z ∈ Icc a b) (hU : ContDiffAt ℝ 1 U (ψ z)) :
      Area.jacobian X (ψ z) *
          chartDivergence X (fun x => fderiv ℝ X x (U x)) (ψ z) =
        ∑ j, fderiv ℝ (G U j) z (Pi.single j 1) := by
    let V (x : LocalModel (n + 1)) := Area.jacobian X x • U x
    have hV : ContDiffAt ℝ 1 V (ψ z) :=
      (contDiffAt_chartJacobian (hX z hz) (himm z hz)).smul hU
    have hWeighted : Area.jacobian X (ψ z) *
        chartDivergence X (fun x => fderiv ℝ X x (U x)) (ψ z) =
        ∑ j, fderiv ℝ V (ψ z) (coordinateVector j) j :=
      chartJacobian_mul_chartDivergence_pushforward (hX z hz) hU.differentiableAt_one (himm z hz)
    rw [hWeighted]
    apply Finset.sum_congr rfl
    intro j _
    have hDir : ψ (Pi.single j (1 : ℝ)) = coordinateVector j := by
      rw [coordinateVector, EuclideanSpace.basisFun_apply]
      rfl
    change fderiv ℝ V (ψ z) (coordinateVector j) j =
      fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) j) ∘ V ∘ ψ) z (Pi.single j 1)
    have hψderiv : fderiv ℝ (⇑ψ) z = ψ.toContinuousLinearMap :=
      ψ.toContinuousLinearMap.fderiv
    rw [(EuclideanSpace.proj (𝕜 := ℝ) j).fderiv_comp_left
        (hV.differentiableAt_one.comp z ψ.toContinuousLinearMap.differentiableAt),
      fderiv_comp z hV.differentiableAt_one ψ.toContinuousLinearMap.differentiableAt,
      hψderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    change _ = fderiv ℝ V (ψ z) (ψ (Pi.single j (1 : ℝ))) j
    rw [hDir]
  have hIminus :
      (∫ z in Icc a b', Area.jacobian X (ψ z) *
        chartDivergence X (fun x => fderiv ℝ X x (Uminus x)) (ψ z)) =
        ∫ z in Icc a b', ∑ j, fderiv ℝ (G Uminus j) z (Pi.single j 1) := by
    exact setIntegral_congr_fun measurableSet_Icc fun z hz => hD Uminus z (hsub₁ hz) (hminus z hz)
  have hIplus :
      (∫ z in Icc a' b, Area.jacobian X (ψ z) *
        chartDivergence X (fun x => fderiv ℝ X x (Uplus x)) (ψ z)) =
        ∫ z in Icc a' b, ∑ j, fderiv ℝ (G Uplus j) z (Pi.single j 1) := by
    exact setIntegral_congr_fun measurableSet_Icc fun z hz => hD Uplus z (hsub₂ hz) (hplus z hz)
  change (∫ z in Icc a b', Area.jacobian X (ψ z) *
      chartDivergence X (fun x => fderiv ℝ X x (Uminus x)) (ψ z)) +
    (∫ z in Icc a' b, Area.jacobian X (ψ z) *
      chartDivergence X (fun x => fderiv ℝ X x (Uplus x)) (ψ z)) =
    ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      Area.jacobian X (ψ (i.insertNth c y)) *
        (Uminus (ψ (i.insertNth c y)) i - Uplus (ψ (i.insertNth c y)) i)
  rw [hIminus, hIplus]
  have hh := integral_split_box_divergence hab i hac hcb
    (Fminus := G Uminus) (Fplus := G Uplus)
    (fun j z hz => hG Uminus j z (hsub₁ hz) (hminus z hz))
    (fun j z hz => hG Uplus j z (hsub₂ hz) (hplus z hz))
    (fun j z hz he => by change _ * Uminus (WithLp.toLp 2 z) j = _; rw [hzminus j z hz he, mul_zero])
    (fun j z hz he => by change _ * Uplus (WithLp.toLp 2 z) j = _; rw [hzplus j z hz he, mul_zero])
  simpa only [G, mul_sub] using hh

end YauGap.Limit
