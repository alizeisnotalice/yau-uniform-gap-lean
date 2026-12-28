module

public import YauGap.Limit.JumpChart
public import YauGap.Geometry.ReillyFaceGeometry
public import YauGap.Area.Integral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The common face carries the actual Hausdorff jump flux -/

@[expose] public noncomputable section

namespace YauGap.Limit

open MeasureTheory Set Function
open YauGap.Geometry
open scoped MeasureTheory ContDiff InnerProductSpace

variable {n m : ℕ}

local notation "Y" => LocalModel (n + 1)
local notation "Z" => LocalModel m

/-- In a regular hypersurface-flattening chart the two volume divergences
are balanced by the jump flux against actual induced surface measure. -/
theorem integral_chart_split_surface_flux {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    (i : Fin (n + 1)) {c : ℝ} (hac : a i ≤ c) (hcb : c ≤ b i)
    {X : Y → Z} {O : Set Y}
    (hReg : Area.Regular O X) (hSub : (WithLp.toLp 2) '' Icc a b ⊆ O)
    {Uminus Uplus : Y → Y} {Hminus Hplus Hface : Z → ℝ}
    (hminus : ∀ z ∈ Icc a (Function.update b i c), ContDiffAt ℝ 1 Uminus (WithLp.toLp 2 z))
    (hplus : ∀ z ∈ Icc (Function.update a i c) b, ContDiffAt ℝ 1 Uplus (WithLp.toLp 2 z))
    (hzminus : ∀ j, ∀ z ∈ Icc a (Function.update b i c),
      z j = a j ∨ z j = b j → Uminus (WithLp.toLp 2 z) j = 0)
    (hzplus : ∀ j, ∀ z ∈ Icc (Function.update a i c) b,
      z j = a j ∨ z j = b j → Uplus (WithLp.toLp 2 z) j = 0)
    (hdminus : ∀ z ∈ Icc a (Function.update b i c),
      Hminus (X (WithLp.toLp 2 z)) =
        chartDivergence X (fun x => fderiv ℝ X x (Uminus x)) (WithLp.toLp 2 z))
    (hdplus : ∀ z ∈ Icc (Function.update a i c) b,
      Hplus (X (WithLp.toLp 2 z)) =
        chartDivergence X (fun x => fderiv ℝ X x (Uplus x)) (WithLp.toLp 2 z))
    (hface : ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      let p := WithLp.toLp 2 (i.insertNth c y)
      Hface (X p) =
        ⟪fderiv ℝ X p (Uminus p - Uplus p), chartUpperFaceNormal X p i⟫_ℝ)
    (hmminus : AEStronglyMeasurable Hminus ((μHE[n + 1] : Measure Z).restrict
      (X '' ((WithLp.toLp 2) '' Icc a (Function.update b i c)))))
    (hmplus : AEStronglyMeasurable Hplus ((μHE[n + 1] : Measure Z).restrict
      (X '' ((WithLp.toLp 2) '' Icc (Function.update a i c) b))))
    (hmface : AEStronglyMeasurable Hface ((μHE[n] : Measure Z).restrict
      ((X ∘ coordinateFaceLift i c) '' ((WithLp.toLp 2) '' Icc (a ∘ i.succAbove) (b ∘ i.succAbove))))) :
    ((∫ q in X '' ((WithLp.toLp 2) '' Icc a (Function.update b i c)), Hminus q ∂μHE[n + 1]) +
      ∫ q in X '' ((WithLp.toLp 2) '' Icc (Function.update a i c) b), Hplus q ∂μHE[n + 1]) =
      ∫ q in (X ∘ coordinateFaceLift i c) '' ((WithLp.toLp 2) ''
        Icc (a ∘ i.succAbove) (b ∘ i.succAbove)), Hface q ∂μHE[n] := by
  let ψ := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
  let η := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let F := coordinateFaceLift i c
  let Sminus := Icc a (Function.update b i c)
  let Splus := Icc (Function.update a i c) b
  let Sface := Icc (a ∘ i.succAbove) (b ∘ i.succAbove)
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
  have hsubminus : Sminus ⊆ Icc a b := fun _ h => ⟨h.1, h.2.trans h₁⟩
  have hsubplus : Splus ⊆ Icc a b := fun _ h => ⟨h₂.trans h.1, h.2⟩
  have hψO {z : Fin (n + 1) → ℝ} (hz : z ∈ Icc a b) : ψ z ∈ O :=
    hSub ⟨z, hz, rfl⟩
  have hX (z : Fin (n + 1) → ℝ) (hz : z ∈ Icc a b) : ContDiffAt ℝ 2 X (ψ z) :=
    ((hReg.2.1 _ (hψO hz)).contDiffAt (hReg.1.mem_nhds (hψO hz))).of_le (by simp)
  have himm (z : Fin (n + 1) → ℝ) (hz : z ∈ Icc a b) : Injective (fderiv ℝ X (ψ z)) :=
    hReg.2.2.1 _ (hψO hz)
  have hψ : MeasurableEmbedding ψ := ψ.toHomeomorph.measurableEmbedding
  have hψmp : MeasurePreserving ψ := PiLp.volume_preserving_toLp (Fin (n + 1))
  have hVol {S : Set (Fin (n + 1) → ℝ)} (hS : MeasurableSet S) (hSO : S ⊆ Icc a b)
      {H : Z → ℝ} (hm : AEStronglyMeasurable H ((μHE[n + 1] : Measure Z).restrict (X '' (ψ '' S)))) :
      (∫ q in X '' (ψ '' S), H q ∂μHE[n + 1]) = ∫ z in S, Area.jacobian X (ψ z) * H (X (ψ z)) := by
    rw [Area.integral_image hReg (hψ.measurableSet_image.mpr hS) (image_mono hSO |>.trans hSub) hm]
    exact hψmp.setIntegral_image_emb hψ _ _
  change (∫ q in X '' (ψ '' Sminus), Hminus q ∂μHE[n + 1]) +
    (∫ q in X '' (ψ '' Splus), Hplus q ∂μHE[n + 1]) =
      ∫ q in (X ∘ F) '' (η '' Sface), Hface q ∂μHE[n]
  rw [hVol measurableSet_Icc hsubminus hmminus, hVol measurableSet_Icc hsubplus hmplus]
  have heminus :
      (∫ z in Sminus, Area.jacobian X (ψ z) * Hminus (X (ψ z))) =
        ∫ z in Sminus, Area.jacobian X (ψ z) *
          chartDivergence X (fun x => fderiv ℝ X x (Uminus x)) (ψ z) :=
    setIntegral_congr_fun measurableSet_Icc fun z hz => congrArg (_ * ·) (hdminus z hz)
  have heplus :
      (∫ z in Splus, Area.jacobian X (ψ z) * Hplus (X (ψ z))) =
        ∫ z in Splus, Area.jacobian X (ψ z) *
          chartDivergence X (fun x => fderiv ℝ X x (Uplus x)) (ψ z) :=
    setIntegral_congr_fun measurableSet_Icc fun z hz => congrArg (_ * ·) (hdplus z hz)
  rw [heminus, heplus]
  change ((∫ z in Icc a (Function.update b i c), Area.jacobian X (WithLp.toLp 2 z) *
      chartDivergence X (fun x => fderiv ℝ X x (Uminus x)) (WithLp.toLp 2 z)) +
      ∫ z in Icc (Function.update a i c) b, Area.jacobian X (WithLp.toLp 2 z) *
        chartDivergence X (fun x => fderiv ℝ X x (Uplus x)) (WithLp.toLp 2 z)) = _
  rw [integral_chart_split_box_divergence hab i hac hcb hX himm hminus hplus hzminus hzplus]
  have hfmem (y : Fin n → ℝ) (hy : y ∈ Sface) : i.insertNth c y ∈ Icc a b := by
    constructor
    · intro j
      refine Fin.succAboveCases i ?_ (fun k => ?_) j
      · simpa using hac
      · simpa using hy.1 k
    · intro j
      refine Fin.succAboveCases i ?_ (fun k => ?_) j
      · simpa using hcb
      · simpa using hy.2 k
  have hF (y : Fin n → ℝ) : F (η y) = ψ (i.insertNth c y) :=
    coordinateFaceLift_eq_insertNth i c (η y)
  have hSface : η '' Sface ⊆ F ⁻¹' O := by
    rintro _ ⟨y, hy, rfl⟩
    change F (η y) ∈ O
    rw [hF]
    exact hψO (hfmem y hy)
  have hη : MeasurableEmbedding η := η.toHomeomorph.measurableEmbedding
  have hηmp : MeasurePreserving η := PiLp.volume_preserving_toLp (Fin n)
  rw [Area.integral_image (regular_comp_coordinateFaceLift hReg i c)
    (hη.measurableSet_image.mpr measurableSet_Icc) hSface hmface,
    hηmp.setIntegral_image_emb hη]
  apply setIntegral_congr_fun measurableSet_Icc
  intro y hy
  have hXf : DifferentiableAt ℝ X (F (η y)) := by
    rw [hF]
    exact (hX _ (hfmem y hy)).differentiableAt (by norm_num)
  have hIf : Injective (fderiv ℝ X (F (η y))) := by
    rw [hF]
    exact himm _ (hfmem y hy)
  have hFlux :
      ⟪fderiv ℝ X (F (η y)) (Uminus (F (η y)) - Uplus (F (η y))),
        chartUpperFaceNormal X (F (η y)) i⟫_ℝ * Area.jacobian (X ∘ F) (η y) =
      (Uminus (F (η y)) - Uplus (F (η y))) i * Area.jacobian X (F (η y)) :=
    chartUpperFaceNormal_fluxDensity hXf hIf _
  have heq : Hface (X (F (η y))) =
      ⟪fderiv ℝ X (F (η y)) (Uminus (F (η y)) - Uplus (F (η y))),
        chartUpperFaceNormal X (F (η y)) i⟫_ℝ := by
    rw [hF]
    exact hface y hy
  change Area.jacobian X (ψ (i.insertNth c y)) *
      (Uminus (ψ (i.insertNth c y)) i - Uplus (ψ (i.insertNth c y)) i) =
      Area.jacobian (X ∘ F) (η y) * Hface (X (F (η y)))
  rw [← hF, heq]
  exact (mul_comm _ _).trans (hFlux.symm.trans (mul_comm _ _))

end YauGap.Limit
