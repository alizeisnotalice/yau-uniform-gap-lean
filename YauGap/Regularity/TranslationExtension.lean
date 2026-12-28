module

public import YauGap.Regularity.Translation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

@[expose] public noncomputable section

open scoped MeasureTheory
open Filter Function MeasureTheory Set

namespace YauGap.Regularity

variable {n : ℕ} {K : Set (E n)}

abbrev coordinateVolume (K : Set (E n)) : Measure K :=
  volume.comap (fun x : K => x.val)

private def extendScalar (f : K → ℝ) : E n → ℝ :=
  Function.extend Subtype.val f 0

private theorem extendScalar_apply_mem (f : K → ℝ) (x : K) :
    extendScalar f x = f x :=
  Subtype.val_injective.extend_apply f 0 x

private theorem extendScalar_apply_notMem (f : K → ℝ) {x : E n} (hx : x ∉ K) :
    extendScalar f x = 0 := by
  exact Function.extend_apply' (f := (Subtype.val : K → E n)) f (fun _ => 0) x
    (fun ⟨y, hy⟩ => hx (hy ▸ y.property))

private theorem extendScalar_eq_indicator (f : K → ℝ) :
    K.indicator (extendScalar f) = extendScalar f := by
  funext x
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, extendScalar_apply_notMem f hx]

private theorem memLp_extendScalar (hK : MeasurableSet K)
    (f : Lp ℝ 2 (coordinateVolume K)) : MemLp (extendScalar f) 2 volume := by
  rw [← extendScalar_eq_indicator (f : K → ℝ), memLp_indicator_iff_restrict hK.nullMeasurableSet,
    ← hK.map_subtypeVal_volume, (MeasurableEmbedding.subtypeVal hK).memLp_map_measure_iff]
  have he : extendScalar (f : K → ℝ) ∘ Subtype.val = f := funext (extendScalar_apply_mem f)
  rw [he]
  exact Lp.memLp f

/-- An almost-everywhere assertion on the compact coordinate subtype, expressed in ambient space. -/
theorem ae_coordinateVolume_iff (hK : MeasurableSet K) {p : K → Prop} :
    (∀ᵐ x : K ∂coordinateVolume K, p x) ↔
      ∀ᵐ x : E n ∂volume, ∀ hx : x ∈ K, p ⟨x, hx⟩ := by
  let P (x : E n) := ∀ hx : x ∈ K, p ⟨x, hx⟩
  calc
    (∀ᵐ x : K ∂coordinateVolume K, p x) ↔ ∀ᵐ x : K ∂coordinateVolume K, P x.val :=
      ⟨fun h => h.mono fun x hx => fun _ => hx, fun h => h.mono fun x hx => hx x.property⟩
    _ ↔ ∀ᵐ x : E n ∂volume.restrict K, P x := (ae_restrict_iff_subtype hK).symm
    _ ↔ ∀ᵐ x : E n ∂volume, x ∈ K → P x := ae_restrict_iff' hK
    _ ↔ ∀ᵐ x : E n ∂volume, P x :=
      ⟨fun h => h.mono fun _ hx => fun hmem => hx hmem hmem,
        fun h => h.mono fun _ hx => fun _ => hx⟩

/-- Extend by zero from the coordinate subtype to full Euclidean `L²`. -/
@[no_expose] def l2ExtendByZero (hK : MeasurableSet K) :
    Lp ℝ 2 (coordinateVolume K) →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (E n)) where
  toFun f := (memLp_extendScalar hK f).toLp (extendScalar f)
  map_add' f g := by
    apply Lp.ext
    have hsubAE : ∀ᵐ x : K ∂coordinateVolume K, (f + g) x = f x + g x := Lp.coeFn_add f g
    filter_upwards [(memLp_extendScalar hK (f + g)).coeFn_toLp,
      Lp.coeFn_add ((memLp_extendScalar hK f).toLp (extendScalar f))
        ((memLp_extendScalar hK g).toLp (extendScalar g)),
      (memLp_extendScalar hK f).coeFn_toLp, (memLp_extendScalar hK g).coeFn_toLp,
      (ae_coordinateVolume_iff hK).mp hsubAE] with x hx hsum hf hg hsub
    simp only [Pi.add_apply] at hsum
    rw [hx, hsum, hf, hg]
    by_cases h : x ∈ K
    · exact (extendScalar_apply_mem (f + g) ⟨x, h⟩).trans
        ((hsub h).trans (by rw [extendScalar_apply_mem f ⟨x, h⟩, extendScalar_apply_mem g ⟨x, h⟩]))
    · simp [extendScalar_apply_notMem _ h]
  map_smul' c f := by
    apply Lp.ext
    have hsubAE : ∀ᵐ x : K ∂coordinateVolume K, (c • f) x = c • f x := Lp.coeFn_smul c f
    filter_upwards [(memLp_extendScalar hK (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_extendScalar hK f).toLp (extendScalar f)),
      (memLp_extendScalar hK f).coeFn_toLp,
      (ae_coordinateVolume_iff hK).mp hsubAE] with x hx hsmul hf hsub
    simp only [Pi.smul_apply] at hsmul
    simp only [RingHom.id_apply]
    rw [hx, hsmul, hf]
    by_cases h : x ∈ K
    · exact (extendScalar_apply_mem (c • f) ⟨x, h⟩).trans
        ((hsub h).trans (by rw [extendScalar_apply_mem f ⟨x, h⟩]))
    · simp [extendScalar_apply_notMem _ h]
  norm_map' f := by
    change ‖(memLp_extendScalar hK f).toLp (extendScalar f)‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, ← extendScalar_eq_indicator (f : K → ℝ),
      eLpNorm_indicator_eq_eLpNorm_restrict hK.nullMeasurableSet, ← hK.map_subtypeVal_volume,
      (MeasurableEmbedding.subtypeVal hK).eLpNorm_map_measure]
    congr 2
    exact funext (extendScalar_apply_mem f)

theorem l2ExtendByZero_ae_mem (hK : MeasurableSet K) (f : Lp ℝ 2 (coordinateVolume K)) :
    ∀ᵐ x : E n ∂volume, ∀ hx : x ∈ K, l2ExtendByZero hK f x = f ⟨x, hx⟩ := by
  filter_upwards [(memLp_extendScalar hK f).coeFn_toLp] with x h hx
  exact h.trans (extendScalar_apply_mem f ⟨x, hx⟩)

theorem l2ExtendByZero_ae_notMem (hK : MeasurableSet K) (f : Lp ℝ 2 (coordinateVolume K)) :
    ∀ᵐ x : E n ∂volume, x ∉ K → l2ExtendByZero hK f x = 0 := by
  filter_upwards [(memLp_extendScalar hK f).coeFn_toLp] with x h hx
  exact h.trans (extendScalar_apply_notMem f hx)

end YauGap.Regularity
