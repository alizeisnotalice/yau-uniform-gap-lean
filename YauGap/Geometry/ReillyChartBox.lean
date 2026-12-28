module

public import YauGap.Geometry.ReillyChartDivergence
public import YauGap.Area.Integral
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

open scoped BigOperators MeasureTheory
open Filter Function MeasureTheory Set

namespace YauGap.Geometry

noncomputable section

variable {n m : ℕ}

/-- The weighted divergence theorem in a single regular chart on a closed parameter box.
The right side uses contravariant components and the full chart Jacobian. -/
theorem integral_chartJacobian_mul_chartDivergence_box
    {X : LocalModel (n + 1) → LocalModel m} {U : LocalModel (n + 1) → LocalModel (n + 1)}
    {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    (hX : ∀ z ∈ Icc a b, ContDiffAt ℝ 2 X (WithLp.toLp 2 z))
    (hU : ∀ z ∈ Icc a b, ContDiffAt ℝ 1 U (WithLp.toLp 2 z))
    (himm : ∀ z ∈ Icc a b, Injective (fderiv ℝ X (WithLp.toLp 2 z))) :
    (∫ z in Icc a b, Area.jacobian X (WithLp.toLp 2 z) *
      chartDivergence X (fun x => fderiv ℝ X x (U x)) (WithLp.toLp 2 z)) =
      ∑ i : Fin (n + 1),
        ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          Area.jacobian X (WithLp.toLp 2 (i.insertNth (b i) y)) *
            U (WithLp.toLp 2 (i.insertNth (b i) y)) i) -
          ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            Area.jacobian X (WithLp.toLp 2 (i.insertNth (a i) y)) *
              U (WithLp.toLp 2 (i.insertNth (a i) y)) i) := by
  let ψ := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
  let V (x : LocalModel (n + 1)) := Area.jacobian X x • U x
  let G (i : Fin (n + 1)) (z : Fin (n + 1) → ℝ) := V (ψ z) i
  let DG (i : Fin (n + 1)) (z : Fin (n + 1) → ℝ) := fderiv ℝ (G i) z
  have hV (z : Fin (n + 1) → ℝ) (hz : z ∈ Icc a b) : ContDiffAt ℝ 1 V (ψ z) :=
    (contDiffAt_chartJacobian (hX z hz) (himm z hz)).smul (hU z hz)
  have hG (i : Fin (n + 1)) (z : Fin (n + 1) → ℝ) (hz : z ∈ Icc a b) :
      ContDiffAt ℝ 1 (G i) z := by
    change ContDiffAt ℝ 1 ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ V ∘ ψ) z
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z
      ((hV z hz).comp z ψ.toContinuousLinearMap.contDiff.contDiffAt)
  have hC (i : Fin (n + 1)) : ContinuousOn (G i) (Icc a b) :=
    fun z hz => (hG i z hz).continuousAt.continuousWithinAt
  have hD (z : Fin (n + 1) → ℝ)
      (hz : z ∈ (Set.pi Set.univ fun i => Ioo (a i) (b i)) \ (∅ : Set (Fin (n + 1) → ℝ)))
      (i : Fin (n + 1)) : HasFDerivAt (G i) (DG i z) z := by
    have hzbox : z ∈ Icc a b :=
      ⟨fun j => ((Set.mem_pi.mp hz.1) j (Set.mem_univ j)).1.le,
        fun j => ((Set.mem_pi.mp hz.1) j (Set.mem_univ j)).2.le⟩
    exact (hG i z hzbox).differentiableAt_one.hasFDerivAt
  have hI : IntegrableOn (fun z => ∑ i, DG i z (Pi.single i 1)) (Icc a b) := by
    apply ContinuousOn.integrableOn_Icc
    apply continuousOn_finsetSum
    intro i _ z hz
    exact (((hG i z hz).continuousAt_fderiv (by norm_num)).clm_apply
      continuousAt_const).continuousWithinAt
  have hbox := integral_divergence_of_hasFDerivAt_off_countable' a b hab G DG ∅ countable_empty hC hD hI
  calc
    _ = ∫ z in Icc a b, ∑ i, DG i z (Pi.single i 1) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro z hz
      change Area.jacobian X (ψ z) * chartDivergence X (fun x => fderiv ℝ X x (U x)) (ψ z) = _
      have hWeighted : Area.jacobian X (ψ z) *
          chartDivergence X (fun x => fderiv ℝ X x (U x)) (ψ z) =
          ∑ i, fderiv ℝ V (ψ z) (coordinateVector i) i :=
        chartJacobian_mul_chartDivergence_pushforward (hX z hz) (hU z hz).differentiableAt_one
          (himm z hz)
      rw [hWeighted]
      apply Finset.sum_congr rfl
      intro i _
      have hDir : ψ (Pi.single i (1 : ℝ)) = coordinateVector i := by
        rw [coordinateVector, EuclideanSpace.basisFun_apply]
        rfl
      have hψdiff : fderiv ℝ (⇑ψ) z = ψ.toContinuousLinearMap := ψ.hasFDerivAt.fderiv
      change fderiv ℝ V (ψ z) (coordinateVector i) i =
        fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ V ∘ ψ) z (Pi.single i 1)
      rw [(EuclideanSpace.proj (𝕜 := ℝ) i).fderiv_comp_left
          ((hV z hz).differentiableAt_one.comp z ψ.toContinuousLinearMap.differentiableAt),
        fderiv_comp z (hV z hz).differentiableAt_one ψ.toContinuousLinearMap.differentiableAt,
        hψdiff, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply]
      change _ = fderiv ℝ V (ψ z) (ψ (Pi.single i (1 : ℝ))) i
      rw [hDir]
    _ = _ := hbox

/-- On the image of a single parameter box, the coordinate divergence theorem is an
identity for the actual normalized Hausdorff integral of the intrinsic divergence. -/
theorem integral_image_box_chartDivergence_eq_faces
    {X : LocalModel (n + 1) → LocalModel m} {O : Set (LocalModel (n + 1))}
    {U : LocalModel (n + 1) → LocalModel (n + 1)} {H : LocalModel m → ℝ}
    {a b : Fin (n + 1) → ℝ} (hab : a ≤ b) (hReg : Area.Regular O X)
    (hSub : (WithLp.toLp 2) '' Icc a b ⊆ O)
    (hU : ∀ z ∈ Icc a b, ContDiffAt ℝ 1 U (WithLp.toLp 2 z))
    (hfun : ∀ z ∈ Icc a b, H (X (WithLp.toLp 2 z)) =
      chartDivergence X (fun x => fderiv ℝ X x (U x)) (WithLp.toLp 2 z))
    (hH : AEStronglyMeasurable H ((μHE[n + 1] : Measure (LocalModel m)).restrict
      (X '' ((WithLp.toLp 2) '' Icc a b)))) :
    (∫ q in X '' ((WithLp.toLp 2) '' Icc a b), H q ∂μHE[n + 1]) =
      ∑ i : Fin (n + 1),
        ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          Area.jacobian X (WithLp.toLp 2 (i.insertNth (b i) y)) *
            U (WithLp.toLp 2 (i.insertNth (b i) y)) i) -
          ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            Area.jacobian X (WithLp.toLp 2 (i.insertNth (a i) y)) *
              U (WithLp.toLp 2 (i.insertNth (a i) y)) i) := by
  let ψ := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
  have hψ : MeasurableEmbedding ψ := ψ.toHomeomorph.measurableEmbedding
  have hψmp : MeasurePreserving ψ := PiLp.volume_preserving_toLp (Fin (n + 1))
  have hS : MeasurableSet (ψ '' Icc a b) := hψ.measurableSet_image.mpr measurableSet_Icc
  have hψO (z : Fin (n + 1) → ℝ) (hz : z ∈ Icc a b) : ψ z ∈ O :=
    hSub ⟨z, hz, rfl⟩
  have hX (z : Fin (n + 1) → ℝ) (hz : z ∈ Icc a b) : ContDiffAt ℝ 2 X (ψ z) :=
    ((hReg.2.1 (ψ z) (hψO z hz)).contDiffAt (hReg.1.mem_nhds (hψO z hz))).of_le (by simp)
  have himm (z : Fin (n + 1) → ℝ) (hz : z ∈ Icc a b) :
      Injective (fderiv ℝ X (ψ z)) := hReg.2.2.1 (ψ z) (hψO z hz)
  calc
    _ = ∫ x in ψ '' Icc a b, Area.jacobian X x * H (X x) :=
      Area.integral_image hReg hS hSub hH
    _ = ∫ z in Icc a b, Area.jacobian X (ψ z) * H (X (ψ z)) :=
      hψmp.setIntegral_image_emb hψ _ _
    _ = ∫ z in Icc a b, Area.jacobian X (ψ z) *
          chartDivergence X (fun x => fderiv ℝ X x (U x)) (ψ z) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro z hz
      exact congrArg (fun val => Area.jacobian X (ψ z) * val) (hfun z hz)
    _ = _ := integral_chartJacobian_mul_chartDivergence_box hab hX hU himm

end

end YauGap.Geometry
