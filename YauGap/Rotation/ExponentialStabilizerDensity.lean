module

public import YauGap.Rotation.ExponentialStabilizerHaar
public import YauGap.Rotation.ExponentialDensity

@[expose] public section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Topology

namespace YauGap.Rotation

noncomputable section

variable {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] [FiniteDimensional ℝ F] [Fintype ι] [DecidableEq ι]

/-- Haar measure on the actual stabilizer has a uniformly bounded positive real
density in small trace-normalized coordinates. This form transports integrals of all
real tests on measurable subsets of the chart. -/
theorem exists_stabilizer_haar_density (b : OrthonormalBasis ι ℝ F) (y : F)
    {μ : Measure (orthogonalStabilizer y)} [Measure.IsHaarMeasure μ] :
    ∃ u ∈ 𝓝 (0 : stabilizerCoordinates b y), IsOpen u ∧
      ∃ (a B : ℝ) (ρ : stabilizerCoordinates b y → ℝ),
        0 < a ∧ Measurable ρ ∧ IntegrableOn ρ u ∧
        (∀ x, a ≤ ρ x ∧ ρ x ≤ B) ∧
        ∀ (s : Set (stabilizerCoordinates b y)), MeasurableSet s → s ⊆ u →
          MeasurableSet (stabilizerExp b y '' s) ∧
          ∀ q : orthogonalStabilizer y → ℝ,
            (∫ x in s, ρ x * q (stabilizerExp b y x)) = ∫ U in (stabilizerExp b y '' s), q U ∂μ := by
  obtain ⟨u, hu, huOpen, _, hP, c₁, c₂, hc₁, h₁t, _, h₂t, hcomp⟩ :=
    exists_stabilizer_haar_chart b y (μ := μ)
  let E := stabilizerCoordinates b y
  let G := orthogonalStabilizer y
  let f : E → G := stabilizerExp b y
  let P : u → G := fun x ↦ f x
  have hP' : MeasurableEmbedding P := hP
  let coordMeasure : Measure u := μ.comap P
  let ν : Measure E := coordMeasure.map Subtype.val
  let m : Measure E := volume.restrict u
  have himg (s : Set E) :
      P '' (Subtype.val ⁻¹' s : Set u) = f '' (s ∩ u) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ⟨hx, x.property⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hu⟩, rfl⟩
      exact ⟨⟨x, hu⟩, hx, rfl⟩
  have hν (s : Set E) (hs : MeasurableSet s) : ν s = μ (f '' (s ∩ u)) := by
    rw [Measure.map_apply measurable_subtypeVal hs,
      Measure.comap_apply _ hP'.injective (fun _ ht ↦ hP'.measurableSet_image.mpr ht)
        _ (measurable_subtypeVal hs),
      himg]
  have hνFin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [hν _ MeasurableSet.univ]
    exact measure_lt_top μ _
  let a₀ := c₁⁻¹
  let b₀ := max c₂ a₀
  have ha : 0 < a₀ := ENNReal.inv_pos.mpr h₁t
  have hat : a₀ ≠ ⊤ := ENNReal.inv_ne_top.mpr hc₁.ne'
  have hbt : b₀ ≠ ⊤ := (max_lt h₂t.lt_top hat.lt_top).ne
  have hab : a₀ ≤ b₀ := le_max_right _ _
  have hlo : a₀ • m ≤ ν := Measure.le_iff.mpr fun s hs ↦ by
    have h := (hcomp (s ∩ u) inter_subset_right).1
    have h' := mul_le_mul' (le_refl a₀) h
    change _ ≤ c₁⁻¹ * (c₁ * μ (f '' (s ∩ u))) at h'
    rw [← mul_assoc, ENNReal.inv_mul_cancel hc₁.ne' h₁t, one_mul] at h'
    rw [hν _ hs, smul_apply, Measure.restrict_apply hs, smul_eq_mul]
    exact h'
  have hhi : ν ≤ b₀ • m := Measure.le_iff.mpr fun s hs ↦ by
    rw [hν _ hs, smul_apply, Measure.restrict_apply hs, smul_eq_mul]
    exact ((hcomp (s ∩ u) inter_subset_right).2).trans
      (mul_le_mul' (le_max_left c₂ a₀) (le_refl _))
  have hm : SigmaFinite m := by dsimp only [m]; infer_instance
  obtain ⟨ρ, hρm, hρi, hρb, hρeq⟩ := exists_bounded_real_density hab hbt hlo hhi
  refine ⟨u, hu, huOpen, a₀.toReal, b₀.toReal, ρ, ENNReal.toReal_pos ha.ne' hat,
    hρm, hρi, hρb, ?_⟩
  have hf : Measurable f := (continuous_stabilizerExp b y).measurable
  intro s hs hsu
  have himage : P '' (Subtype.val ⁻¹' s : Set u) = f '' s := by
    rw [himg, inter_eq_left.mpr hsu]
  have hMs : MeasurableSet (f '' s) :=
    himage ▸ hP'.measurableSet_image.mpr (measurable_subtypeVal hs)
  refine ⟨hMs, fun q ↦ ?_⟩
  have hνs : (ν.restrict s).map f = μ.restrict (f '' s) := by
    ext z hz
    rw [Measure.map_apply hf hz, Measure.restrict_apply (hf hz), hν _ ((hf hz).inter hs),
      Measure.restrict_apply hz]
    congr 1
    rw [inter_assoc, inter_eq_left.mpr hsu, Set.image_preimage_inter]
  have hEq : (∫ x, ρ x * (s.indicator (q ∘ f)) x ∂(volume.restrict u)) =
      ∫ x, (s.indicator (q ∘ f)) x ∂ν := hρeq _
  have hleft (x : E) :
      ρ x * s.indicator (q ∘ f) x = s.indicator (ρ * (q ∘ f)) x :=
    (Set.indicator_mul_right (i := x) s ρ (q ∘ f)).symm
  have hleftI : (∫ x, ρ x * (s.indicator (q ∘ f)) x ∂(volume.restrict u)) =
      ∫ x in s, ρ x * q (f x) := by
    simp only [hleft, integral_indicator hs, Measure.restrict_restrict_of_subset hsu]
    rfl
  have hright : (∫ x, s.indicator (q ∘ f) x ∂ν) = ∫ x in s, q (f x) ∂ν :=
    integral_indicator hs
  calc
    _ = ∫ x in s, q (f x) ∂ν := hleftI.symm.trans (hEq.trans hright)
    _ = _ := by
      let coordRestrict := coordMeasure.restrict (Subtype.val ⁻¹' s : Set u)
      have hv : MeasurableEmbedding (Subtype.val : u → E) :=
        MeasurableEmbedding.subtypeVal huOpen.measurableSet
      have hmap : coordRestrict.map Subtype.val = ν.restrict s :=
        (Measure.restrict_map (μ := coordMeasure) hv.measurable hs).symm
      have hcompMap : coordRestrict.map P = μ.restrict (f '' s) := by
        rw [← hνs, ← hmap, Measure.map_map hf hv.measurable]
        rfl
      calc
        _ = ∫ x : u, q (P x) ∂coordRestrict := by
          rw [← hmap]
          exact hv.integral_map (q ∘ f)
        _ = _ := hcompMap ▸ (hP'.integral_map q).symm

end

end YauGap.Rotation
