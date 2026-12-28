module

public import YauGap.Area.Integral
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.AEDisjoint

/-! # Assembling chamber integrals across a volume-null interface -/

@[expose] public noncomputable section

namespace YauGap.Limit

open MeasureTheory Set Function
open scoped MeasureTheory ENNReal

variable {n m : ℕ}
local notation "P" => (Fin (n + 1) → ℝ)

/-- Removing the open side of a coordinate face and putting it back as
the boundary of the other half covers the whole closed box. -/
theorem split_box_union {a b : P} (i : Fin (n + 1)) {c : ℝ}
    (hac : a i ≤ c) (hcb : c ≤ b i) :
    Icc a (Function.update b i c) ∪ Icc (Function.update a i c) b = Icc a b := by
  have hb' : Function.update b i c ≤ b := by
    intro j
    by_cases h : j = i
    · subst j; simpa using hcb
    · simp [Function.update_of_ne h]
  have ha' : a ≤ Function.update a i c := by
    intro j
    by_cases h : j = i
    · subst j; simpa using hac
    · simp [Function.update_of_ne h]
  ext x
  constructor
  · rintro (h | h)
    · exact ⟨h.1, h.2.trans hb'⟩
    · exact ⟨ha'.trans h.1, h.2⟩
  · intro h
    rcases le_total (x i) c with hxi | hxi
    · left
      refine ⟨h.1, fun j => ?_⟩
      by_cases hij : j = i
      · subst j; simpa using hxi
      · simpa [Function.update_of_ne hij] using h.2 j
    · right
      refine ⟨fun j => ?_, h.2⟩
      by_cases hij : j = i
      · subst j; simpa using hxi
      · simpa [Function.update_of_ne hij] using h.1 j

/-- Both closed halves include the common face. Its full-dimensional
measure remains zero after mapping through a regular chart. -/
theorem split_box_image_inter_null {a b : P} (i : Fin (n + 1)) {c : ℝ}
    (hac : a i ≤ c) (hcb : c ≤ b i)
    {X : YauGap.E (n + 1) → YauGap.E m} {O : Set (YauGap.E (n + 1))}
    (hX : Area.Regular O X) (hObox : (WithLp.toLp 2) '' Icc a b ⊆ O) :
    AEDisjoint (μHE[n + 1] : Measure (YauGap.E m))
      (X '' ((WithLp.toLp 2) '' Icc a (Function.update b i c)))
      (X '' ((WithLp.toLp 2) '' Icc (Function.update a i c) b)) := by
  let S := Icc a (Function.update b i c)
  let T := Icc (Function.update a i c) b
  let ψ := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
  have hu : S ∪ T = Icc a b := split_box_union i hac hcb
  have hS : S ⊆ Icc a b := by rw [← hu]; exact subset_union_left
  have hT : T ⊆ Icc a b := by rw [← hu]; exact subset_union_right
  have hI : volume (S ∩ T) = 0 := by
    apply measure_mono_null (t := Function.eval i ⁻¹' ({c} : Set ℝ))
    · intro x hx
      have hle : x i ≤ c := by simpa [S] using hx.1.2 i
      have hge : c ≤ x i := by simpa [T] using hx.2.1 i
      exact le_antisymm hle hge
    · exact Measure.pi_eval_preimage_null (fun _ : Fin (n + 1) => (volume : Measure ℝ))
        (measure_singleton c)
  have hψ : MeasurableEmbedding ψ := ψ.toHomeomorph.measurableEmbedding
  have hm : MeasurePreserving ψ := PiLp.volume_preserving_toLp (Fin (n + 1))
  have hSI : MeasurableSet (ψ '' (S ∩ T)) :=
    hψ.measurableSet_image.mpr (measurableSet_Icc.inter measurableSet_Icc)
  have hvol : volume (ψ '' (S ∩ T)) = 0 := by
    rw [← hm.map_eq, Measure.map_apply hψ.measurable hSI,
      ψ.injective.preimage_image, hI]
  change (μHE[n + 1] : Measure (YauGap.E m)) ((X '' (ψ '' S)) ∩ (X '' (ψ '' T))) = 0
  have hψS : ψ '' S ⊆ O := (image_mono hS).trans hObox
  have hψT : ψ '' T ⊆ O := (image_mono hT).trans hObox
  have hInter : (X '' (ψ '' S)) ∩ (X '' (ψ '' T)) = X '' (ψ '' (S ∩ T)) :=
    (hX.2.2.2.image_inter hψS hψT).symm.trans
      (congrArg (Set.image X) (Set.image_inter (s := S) (t := T) ψ.injective).symm)
  rw [hInter, Area.image_area hX hSI ((image_mono (inter_subset_left.trans hS)).trans hObox),
    Measure.restrict_eq_zero.mpr hvol]
  exact lintegral_zero_measure _

open Classical in
/-- Piecewise integrals on the two closed chambers assemble on their union
when their overlap has zero ambient volume. -/
theorem integral_split_piecewise {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {S T : Set X} (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : AEDisjoint μ S T)
    {f g : X → ℝ} (hf : IntegrableOn f S μ) (hg : IntegrableOn g T μ) :
    (∫ x in S ∪ T, S.piecewise f g x ∂μ) = (∫ x in S, f x ∂μ) + ∫ x in T, g x ∂μ := by
  classical
  have heS : S.piecewise f g =ᵐ[μ.restrict S] f := by
    filter_upwards [ae_restrict_mem hS] with x hx
    exact piecewise_eq_of_mem S f g hx
  have heT : S.piecewise f g =ᵐ[μ.restrict T] g := by
    have hdis : ∀ᵐ x ∂(μ.restrict T), x ∉ S := by
      rw [ae_iff, show {x | ¬x ∉ S} = S by ext x; simp, Measure.restrict_apply hS]
      exact hST.eq
    exact hdis.mono fun x hx => piecewise_eq_of_notMem S f g hx
  rw [setIntegral_union₀ hST hT.nullMeasurableSet (hf.congr heS.symm) (hg.congr heT.symm),
    integral_congr_ae heS, integral_congr_ae heT]

end YauGap.Limit
