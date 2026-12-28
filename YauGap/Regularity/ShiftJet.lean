module

public import YauGap.Regularity.ShiftForm
public import YauGap.Regularity.PullbackPairing

/-! # The shifts of the boundary lift are smooth as a jet-valued family -/

@[expose] public noncomputable section

namespace YauGap.Regularity

open Filter Function InnerProductSpace Set
open scoped ContDiff Topology

variable {n : ℕ} {M : Set (E (n+2))} {U K : Set (E n)} {X : E n → E (n+2)}
    {η : E n → ℝ} {f : E (n+2) → ℝ} {h x : E n}

theorem smooth_parameter_jet {g : E n × E n → ℝ}
    (hg : ContDiffAt ℝ ∞ g (h, x)) (hh : ∀ᶠ z in 𝓝 (h, x), DifferentiableAt ℝ g z) :
    ContDiffAt ℝ ∞ (fun z : E n × E n => jet (fun y => g (z.1,y)) z.2) (h,x) := by
  have hd := (hg.fderiv_right (m := ∞) (by simp)).clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inr ℝ (E n) (E n)))
  have hgrad := (toDual ℝ (E n)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp
    (h,x) hd
  have hp := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (E n)).symm.contDiff.contDiffAt.comp
    (h,x) (hg.prodMk hgrad)
  refine hp.congr_of_eventuallyEq ?_
  filter_upwards [hh] with z hz
  have he : fderiv ℝ (fun y => g (z.1,y)) z.2 =
      (fderiv ℝ g z).comp (ContinuousLinearMap.inr ℝ (E n) (E n)) :=
    (hz.hasFDerivAt.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))).fderiv
  rw [jet, gradient, he]
  rfl

theorem smooth_shift_jet [CompactSpace K] (hX : Patch M U X) (hk : K ⊆ U)
    (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hs : tsupport η ⊆ U) :
    ContDiffAt ℝ ∞ (fun h => jetL2 K (f ∘ (X ∘ shift η h))) 0 := by
  let g := f ∘ shiftedChart X η
  let J := fun z : E n × E n => jet (fun y => g (z.1,y)) z.2
  have hh (z : E n × E n) (hz : shift η z.1 z.2 ∈ U) : ContDiffAt ℝ ∞ g z :=
    hf.contDiffAt.comp z (smooth_shiftedChart hX hη hz)
  have he : ∀ᶠ h in 𝓝 (0 : E n), ∀ x ∈ K, ContDiffAt ℝ ∞ J (h,x) := by
    filter_upwards [eventually_shift_regular hη hc] with h hr x hx
    have hm := mapsTo_iff_image_subset.mpr (shift_image_eq hs hr.1.injective hr.2.1).subset
    refine smooth_parameter_jet (hh (h,x) (hm (hk hx))) ?_
    exact ((smooth_shift_joint hη).continuous.continuousAt (x := (h,x)) |>.eventually
      (hX.1.eventually_mem (hm (hk hx)))).mono fun z hz =>
        (hh z hz).differentiableAt (by simp)
  obtain ⟨W, hw, ho, h₀⟩ := _root_.mem_nhds_iff.mp he
  have hJ := (smooth_family (K := K) (f := J) ho (fun _ hp => hw hp)).contDiffAt
    (ho.mem_nhds h₀)
  exact (ContinuousMap.toLp 2 (jetMeasure K) ℝ).contDiff.contDiffAt.comp 0 hJ

end YauGap.Regularity
