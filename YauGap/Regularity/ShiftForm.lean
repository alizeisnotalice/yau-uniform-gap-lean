module

public import YauGap.Regularity.ShiftMetric
public import YauGap.Regularity.Coefficients

/-! # Smooth operator dependence of the translated Helmholtz form -/

@[expose] public noncomputable section

namespace YauGap.Regularity

open Geometry Filter Function Set
open scoped ContDiff Topology

variable {n : ℕ} {M : Set (E (n+2))} {U K : Set (E n)} {X : E n → E (n+2)}
    {η : E n → ℝ} {h x : E n}

theorem smooth_shift_leading (hX : Patch M U X) (hη : ContDiff ℝ ∞ η)
    (hx : shift η h x ∈ U) (hreg : Injective (fderiv ℝ (X ∘ shift η h) x)) (i j : Fin n) :
    ContDiffAt ℝ ∞ (fun z : E n × E n => leading (X ∘ shift η z.1) i j z.2) (h,x) :=
  (smooth_shift_jacobian hX hη hx hreg).mul
    (joint_inverse_entry (A := fun z => metric (X ∘ shift η z.1) z.2)
      (smooth_shift_metric_entry hX hη hx) (localGram_det_ne_zero hreg) i j)

variable [CompactSpace K]

theorem smooth_restrictC {b : E n → E n → ℝ}
    (hb : ∀ᶠ h in 𝓝 (0 : E n), ∀ x ∈ K, ContDiffAt ℝ ∞ (uncurry b) (h,x)) :
    ContDiffAt ℝ ∞ (fun h => restrictC K (b h)) 0 := by
  obtain ⟨W, hW, ho, h₀⟩ := _root_.mem_nhds_iff.mp hb
  exact (smooth_family (K := K) (f := uncurry b) ho (fun p hp => hW hp)).contDiffAt
    (ho.mem_nhds h₀)

theorem smooth_shift_helmholtz (hX : Patch M U X) (hk : K ⊆ U) (a : ℝ)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ U) :
    ContDiffAt ℝ ∞ (fun h => helmholtz K (X ∘ shift η h) a) 0 := by
  have he : ∀ᶠ h in 𝓝 (0 : E n), ∀ x ∈ K, shift η h x ∈ U ∧
      Injective (fderiv ℝ (X ∘ shift η h) x) := by
    filter_upwards [eventually_shift_regular hη hc, eventually_shift_patch hX hη hc hs]
      with h hr hp x hx
    have hm := mapsTo_iff_image_subset.mpr (shift_image_eq hs hr.1.injective hr.2.1).subset
    exact ⟨hm (hk hx), hp.2.2.1 x (hk hx)⟩
  have hl (i j : Fin n) :
      ContDiffAt ℝ ∞ (fun h => restrictC K (leading (X ∘ shift η h) i j)) 0 := by
    apply smooth_restrictC
    filter_upwards [he] with h hh x hx
    exact smooth_shift_leading hX hη (hh x hx).1 (hh x hx).2 i j
  have hz : ContDiffAt ℝ ∞ (fun h => restrictC K (zeroth (X ∘ shift η h) a)) 0 := by
    apply smooth_restrictC
    filter_upwards [he] with h hh x hx
    exact (smooth_shift_jacobian hX hη (hh x hx).1 (hh x hx).2).mul contDiffAt_const
  have hmap (L R : Jet n →L[ℝ] ℝ) :
      ContDiff ℝ ∞ (integratedForm (jetMeasure K) L R) :=
    ContinuousLinearMap.contDiff (E := C(K, ℝ)) (F := JetSpace K →L[ℝ] JetSpace K →L[ℝ] ℝ) _
  unfold helmholtz
  apply ContDiffAt.sub
  · apply ContDiffAt.sum
    intro i _
    apply ContDiffAt.sum
    intro j _
    exact (hmap (derivativeSlot j) (derivativeSlot i)).contDiffAt.comp
      _ (hl i j)
  · exact (hmap valueSlot valueSlot).contDiffAt.comp _ hz

end YauGap.Regularity
