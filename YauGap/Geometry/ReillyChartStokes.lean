module

public import YauGap.Geometry.ReillyFaceGeometry
public import YauGap.Geometry.ReillyChartBox

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory
open MeasureTheory Set

namespace YauGap.Geometry

noncomputable section

variable {n m : ℕ}

/-- Opening a regular parameter box changes its image by a set of zero induced volume. -/
theorem restrict_image_open_box_eq_closed_box
    {X : LocalModel n → LocalModel m} {O : Set (LocalModel n)} {a b : Fin n → ℝ}
    (hReg : Area.Regular O X) (hSub : WithLp.toLp 2 '' Icc a b ⊆ O) :
    (μHE[n] : Measure (LocalModel m)).restrict
        (X '' (WithLp.toLp 2 '' Set.pi univ (fun i => Ioo (a i) (b i)))) =
      (μHE[n] : Measure (LocalModel m)).restrict (X '' (WithLp.toLp 2 '' Icc a b)) := by
  let ψ := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let A := Set.pi univ (fun i => Ioo (a i) (b i))
  let B := Icc a b
  have hψ : MeasurableEmbedding ψ := ψ.toHomeomorph.measurableEmbedding
  have hψmp : MeasurePreserving ψ := PiLp.volume_preserving_toLp (Fin n)
  have hA : MeasurableSet A := MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ioo)
  have hB : MeasurableSet B := measurableSet_Icc
  have hAB : A ⊆ B := by
    intro x hx
    exact ⟨fun i => ((mem_pi.mp hx i (mem_univ _)).1).le,
      fun i => ((mem_pi.mp hx i (mem_univ _)).2).le⟩
  have hμ : volume.restrict A = volume.restrict B :=
    Measure.restrict_congr_set Measure.univ_pi_Ioo_ae_eq_Icc
  have hμ' (S : Set (Fin n → ℝ)) : volume.restrict (ψ '' S) = (volume.restrict S).map ψ := by
    rw [← hψmp.map_eq, hψ.restrict_map, preimage_image_eq _ hψ.injective]
  change (μHE[n] : Measure (LocalModel m)).restrict (X '' (ψ '' A)) =
    (μHE[n] : Measure (LocalModel m)).restrict (X '' (ψ '' B))
  rw [← Area.map_chartMeasure hReg (hψ.measurableSet_image.mpr hA)
    ((image_mono hAB).trans hSub),
    ← Area.map_chartMeasure hReg (hψ.measurableSet_image.mpr hB) hSub]
  unfold Area.chartMeasure
  rw [hμ' A, hμ' B, hμ]

/-- One closed face of a chart box, with the fixed coordinate `i` equal to `c`. -/
def chartCoordinateFace (X : LocalModel (n + 1) → LocalModel m)
    (a b : Fin (n + 1) → ℝ) (i : Fin (n + 1)) (c : ℝ) : Set (LocalModel m) :=
  (X ∘ coordinateFaceLift i c) ''
    (WithLp.toLp 2 '' Icc (a ∘ i.succAbove) (b ∘ i.succAbove))

theorem insertNth_mem_Icc {a b : Fin (n + 1) → ℝ} {i : Fin (n + 1)}
    {c : ℝ} {y : Fin n → ℝ} (hc : a i ≤ c ∧ c ≤ b i)
    (hy : y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) : i.insertNth c y ∈ Icc a b := by
  constructor
  · intro j
    refine i.succAboveCases ?_ (fun k => ?_) j
    · simpa only [Fin.insertNth_apply_same] using hc.1
    · simpa only [Fin.insertNth_apply_succAbove, Function.comp_apply] using hy.1 k
  · intro j
    refine i.succAboveCases ?_ (fun k => ?_) j
    · simpa only [Fin.insertNth_apply_same] using hc.2
    · simpa only [Fin.insertNth_apply_succAbove, Function.comp_apply] using hy.2 k

theorem mapsTo_coordinateFaceLift_box {a b : Fin (n + 1) → ℝ}
    {i : Fin (n + 1)} {c : ℝ} (hc : a i ≤ c ∧ c ≤ b i) :
    MapsTo (coordinateFaceLift i c)
      (WithLp.toLp 2 '' Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) (WithLp.toLp 2 '' Icc a b) := by
  rintro _ ⟨y, hy, rfl⟩
  rw [coordinateFaceLift_eq_insertNth]
  exact ⟨i.insertNth c y, insertNth_mem_Icc hc hy, rfl⟩

theorem chartCoordinateFace_subset_image_box
    (X : LocalModel (n + 1) → LocalModel m) {a b : Fin (n + 1) → ℝ}
    {i : Fin (n + 1)} {c : ℝ} (hc : a i ≤ c ∧ c ≤ b i) :
    chartCoordinateFace X a b i c ⊆ X '' (WithLp.toLp 2 '' Icc a b) := by
  rintro _ ⟨y, hy, rfl⟩
  exact mem_image_of_mem _ (mapsTo_coordinateFaceLift_box hc hy)

theorem isCompact_chartCoordinateFace
    {X : LocalModel (n + 1) → LocalModel m} {a b : Fin (n + 1) → ℝ}
    {i : Fin (n + 1)} {c : ℝ} (hc : a i ≤ c ∧ c ≤ b i)
    (hX : ContinuousOn X (WithLp.toLp 2 '' Icc a b)) :
    IsCompact (chartCoordinateFace X a b i c) := by
  have hL : IsCompact (WithLp.toLp 2 '' Icc (a ∘ i.succAbove) (b ∘ i.succAbove) :
      Set (LocalModel n)) := isCompact_Icc.image ((EuclideanSpace.equiv (Fin n) ℝ).symm).continuous
  exact hL.image_of_continuousOn
    (hX.comp (contDiff_coordinateFaceLift i c (k := 0)).continuous.continuousOn
      (mapsTo_coordinateFaceLift_box hc))

/-- The chart expression of the flux through a coordinate face agrees with the integral
against the actual induced Hausdorff measure. The normal in `hfun` points toward increasing
values of the fixed coordinate. -/
theorem integral_chartCoordinateFace_flux
    {X : LocalModel (n + 1) → LocalModel m} {O : Set (LocalModel (n + 1))}
    {U : LocalModel (n + 1) → LocalModel (n + 1)} {B : LocalModel m → ℝ}
    {a b : Fin (n + 1) → ℝ} {i : Fin (n + 1)} {c : ℝ}
    (hc : a i ≤ c ∧ c ≤ b i) (hReg : Area.Regular O X)
    (hSub : WithLp.toLp 2 '' Icc a b ⊆ O)
    (hfun : ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      let z := WithLp.toLp 2 (i.insertNth c y)
      B (X z) = ⟪fderiv ℝ X z (U z), chartUpperFaceNormal X z i⟫_ℝ)
    (hB : AEStronglyMeasurable B ((μHE[n] : Measure (LocalModel m)).restrict
      (chartCoordinateFace X a b i c))) :
    (∫ q in chartCoordinateFace X a b i c, B q ∂μHE[n]) =
      ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        Area.jacobian X (WithLp.toLp 2 (i.insertNth c y)) *
          U (WithLp.toLp 2 (i.insertNth c y)) i := by
  let ψ := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let A := Icc (a ∘ i.succAbove) (b ∘ i.succAbove)
  let Φ := coordinateFaceLift i c
  have hψ : MeasurableEmbedding ψ := ψ.toHomeomorph.measurableEmbedding
  have hψmp : MeasurePreserving ψ := PiLp.volume_preserving_toLp (Fin n)
  have hA : MeasurableSet A := measurableSet_Icc
  have hO (y : Fin n → ℝ) (hy : y ∈ A) : Φ (ψ y) ∈ O := by
    change coordinateFaceLift i c (ψ y) ∈ O
    rw [coordinateFaceLift_eq_insertNth]
    exact hSub ⟨i.insertNth c y, insertNth_mem_Icc hc hy, rfl⟩
  have hΦ : ψ '' A ⊆ Φ ⁻¹' O := by
    rintro _ ⟨y, hy, rfl⟩
    exact hO y hy
  calc
    _ = ∫ z in ψ '' A, Area.jacobian (X ∘ Φ) z * B (X (Φ z)) :=
      Area.integral_image (regular_comp_coordinateFaceLift hReg i c)
        (hψ.measurableSet_image.mpr hA) hΦ hB
    _ = ∫ y in A, Area.jacobian (X ∘ Φ) (ψ y) * B (X (Φ (ψ y))) :=
      hψmp.setIntegral_image_emb hψ _ _
    _ = _ := by
      apply setIntegral_congr_fun hA
      intro y hy
      have hz := hO y hy
      have hX : DifferentiableAt ℝ X (Φ (ψ y)) :=
        ((hReg.2.1 _ hz).contDiffAt (hReg.1.mem_nhds hz)).differentiableAt (by simp)
      have hf := chartUpperFaceNormal_fluxDensity (i := i) (c := c) hX
        (hReg.2.2.1 _ hz) (U (Φ (ψ y)))
      have hEq : Φ (ψ y) = WithLp.toLp 2 (i.insertNth c y) :=
        coordinateFaceLift_eq_insertNth i c (ψ y)
      have hBval : B (X (Φ (ψ y))) =
          ⟪fderiv ℝ X (Φ (ψ y)) (U (Φ (ψ y))), chartUpperFaceNormal X (Φ (ψ y)) i⟫_ℝ := by
        rw [hEq]
        exact hfun y hy
      change Area.jacobian (X ∘ Φ) (ψ y) * B (X (Φ (ψ y))) = _
      change ⟪fderiv ℝ X (Φ (ψ y)) (U (Φ (ψ y))), chartUpperFaceNormal X (Φ (ψ y)) i⟫_ℝ *
        Area.jacobian (X ∘ Φ) (ψ y) = U (Φ (ψ y)) i * Area.jacobian X (Φ (ψ y)) at hf
      rw [hBval, mul_comm (Area.jacobian (X ∘ Φ) (ψ y)), hf, hEq]
      exact mul_comm _ _

/-- The single-box Stokes formula for the actual Hausdorff volume and face areas. -/
theorem integral_image_box_chartDivergence_eq_Hausdorff_flux
    {X : LocalModel (n + 1) → LocalModel m} {O : Set (LocalModel (n + 1))}
    {U : LocalModel (n + 1) → LocalModel (n + 1)} {H : LocalModel m → ℝ}
    {B : Fin (n + 1) → ℝ → LocalModel m → ℝ}
    {a b : Fin (n + 1) → ℝ} (hab : a ≤ b) (hReg : Area.Regular O X)
    (hSub : WithLp.toLp 2 '' Icc a b ⊆ O)
    (hU : ∀ z ∈ Icc a b, ContDiffAt ℝ 1 U (WithLp.toLp 2 z))
    (hfun : ∀ z ∈ Icc a b, H (X (WithLp.toLp 2 z)) =
      chartDivergence X (fun x => fderiv ℝ X x (U x)) (WithLp.toLp 2 z))
    (hH : AEStronglyMeasurable H ((μHE[n + 1] : Measure (LocalModel m)).restrict
      (X '' (WithLp.toLp 2 '' Icc a b))))
    (hFlux : ∀ (i : Fin (n + 1)) (c : ℝ), c = a i ∨ c = b i →
      ∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      let z := WithLp.toLp 2 (i.insertNth c y)
      B i c (X z) = ⟪fderiv ℝ X z (U z), chartUpperFaceNormal X z i⟫_ℝ)
    (hB : ∀ (i : Fin (n + 1)) (c : ℝ), c = a i ∨ c = b i →
      AEStronglyMeasurable (B i c) ((μHE[n] : Measure (LocalModel m)).restrict
        (chartCoordinateFace X a b i c))) :
    (∫ q in X '' (WithLp.toLp 2 '' Icc a b), H q ∂μHE[n + 1]) =
      ∑ i : Fin (n + 1),
        ((∫ q in chartCoordinateFace X a b i (b i), B i (b i) q ∂μHE[n]) -
          ∫ q in chartCoordinateFace X a b i (a i), B i (a i) q ∂μHE[n]) := by
  rw [integral_image_box_chartDivergence_eq_faces hab hReg hSub hU hfun hH]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_chartCoordinateFace_flux (U := U) ⟨hab i, le_rfl⟩ hReg hSub
      (hFlux i (b i) (Or.inr rfl)) (hB i (b i) (Or.inr rfl)),
    integral_chartCoordinateFace_flux (U := U) ⟨le_rfl, hab i⟩ hReg hSub
      (hFlux i (a i) (Or.inl rfl)) (hB i (a i) (Or.inl rfl))]

end

end YauGap.Geometry
