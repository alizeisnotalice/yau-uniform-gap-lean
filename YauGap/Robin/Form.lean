module

public import YauGap.Robin.Pair
public import YauGap.Regularity.ShiftForm
public import YauGap.Regularity.ShiftJet

/-! # Local transmission form with a positive interface mass -/

@[expose] public noncomputable section

open MeasureTheory Filter Function Set ContinuousLinearMap
open scoped ContDiff Topology

namespace YauGap.Robin

open Regularity

variable {m n : ℕ} {K U : Set (E m)} {D V : Set (E n)}
    {Q : Set (E (m+2))} {M : Set (E (n+2))}
    {X : E m → E (m+2)} {Y : E n → E (n+2)} {s : ℝ}
    [CompactSpace K] [CompactSpace D]

def form (K : Set (E m)) (D : Set (E n)) [CompactSpace K] [CompactSpace D]
    (s : ℝ) (X : E m → E (m+2)) (Y : E n → E (n+2)) : Bilin (PairSpace K D) :=
  s • restrictedForm (bulk K D) (helmholtz K X 0) +
    restrictedForm (trace K D) (wallMass D Y)

theorem form_apply (p q : PairSpace K D) :
    form K D s X Y p q = s * helmholtz K X 0 p.fst q.fst + wallMass D Y p.snd q.snd := rfl

theorem form_coercive (A : E n →L[ℝ] E m) (hs : 0 < s) (hY : Patch M V Y) (hD : D ⊆ V)
    (hc : IsCoercive (restrictedForm (variations K).subtypeL (helmholtz K X 0))) :
    IsCoercive (restrictedForm (pairVariations K D A).subtypeL (form K D s X Y)) := by
  obtain ⟨c,hc,hb⟩ := hc
  obtain ⟨d,hd,hj⟩ := positive_jacobian hY (isCompact_iff_compactSpace.mpr inferInstance) hD
  apply Robin.coercive_on_variations A (lt_min (mul_pos hs hc) hd)
  intro f hf hsup
  have hbf : c * ‖jetL2 K f‖ ^ 2 ≤ helmholtz K X 0 (jetL2 K f) (jetL2 K f) := by
    rw [sq, ← mul_assoc]
    exact hb ⟨_, Regularity.smooth_mem_variations hf hsup⟩
  have htf := wallMass_lower hY hD hj (fun _ _ => (hf.comp A.contDiff).contDiffAt)
  rw [form_apply, WithLp.prod_norm_sq_eq_of_L2, mul_add]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hbf hs.le
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans htf

theorem smooth_wallMass (hY : Patch M V Y) (hD : D ⊆ V)
    {η : E n → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ V) :
    ContDiffAt ℝ ∞ (fun h => wallMass D (Y ∘ shift η h)) 0 := by
  have hJ : ContDiffAt ℝ ∞ (fun h => restrictC D (Area.jacobian (Y ∘ shift η h))) 0 := by
    apply smooth_restrictC
    filter_upwards [eventually_shift_regular hη hc, eventually_shift_patch hY hη hc hs]
      with h hr hp x hx
    have hm := mapsTo_iff_image_subset.mpr (shift_image_eq hs hr.1.injective hr.2.1).subset
    exact smooth_shift_jacobian hY hη (hm (hD hx)) (hp.2.2.1 x (hD hx))
  let I := ContinuousLinearMap.id ℝ ℝ
  have hi : ContDiff ℝ ∞ (integratedForm (jetMeasure D) I I) :=
    ContinuousLinearMap.contDiff (E := C(D, ℝ)) (F := Bilin (ValueSpace D)) _
  exact hi.contDiffAt.comp _ hJ

theorem smooth_restricted {P H W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (i : H →L[ℝ] W) {B : P → Bilin W} (hB : ContDiffAt ℝ ∞ B 0) :
    ContDiffAt ℝ ∞ (fun h => restrictedForm i (B h)) 0 :=
  ((contDiffAt_const (c := (compL ℝ H W ℝ).flip i)).clm_comp hB).clm_comp contDiffAt_const

theorem smooth_form (A : E n →L[ℝ] E m) (s : ℝ)
    (hX : Patch Q U X) (hY : Patch M V Y) (hK : K ⊆ U) (hD : D ⊆ V)
    {η : E m → ℝ} {θ : E n → ℝ}
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ U)
    (hθ : ContDiff ℝ ∞ θ) (ht : HasCompactSupport θ) (hv : tsupport θ ⊆ V) :
    ContDiffAt ℝ ∞ (fun h => form K D s (X ∘ shift η (A h)) (Y ∘ shift θ h)) 0 := by
  have hx := smooth_shift_helmholtz hX hK 0 hη hc hs
  have hx' : ContDiffAt ℝ ∞ (fun h => helmholtz K (X ∘ shift η (A h)) 0) 0 :=
    (show ContDiffAt ℝ ∞ (fun t => helmholtz K (X ∘ shift η t) 0) (A 0) by
      rw [map_zero]; exact hx).comp _ A.contDiff.contDiffAt
  let C := s • ContinuousLinearMap.id ℝ (Bilin (PairSpace K D))
  exact (C.contDiff.contDiffAt.comp 0 (smooth_restricted (bulk K D) hx')).add
    (smooth_restricted (trace K D) (smooth_wallMass hY hD hθ ht hv))

end YauGap.Robin
