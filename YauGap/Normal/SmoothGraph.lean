module

public import YauGap.Normal.Operator
public import YauGap.ChoiWang
public import YauGap.Geometry.ReillyNormalPair
public import YauGap.Resolvent.Closability

/-! # The centered smooth graph with its first Sobolev norm

The gradient is uniquely determined by the scalar component in the graph
closure. The threshold quadratic form is continuous for this graph norm.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set Function
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Normal

open Resolvent Geometry

variable {n : ℕ} {M : Set (E (n+2))}

def testSpace (hM : Hypersurface M) : Submodule ℝ (PairL2 M) :=
  smoothGraph hM ⊓ (centered hM).comap (fstL M).toLinearMap

def embed (hM : Hypersurface M) : testSpace hM →L[ℝ] centered hM :=
  ((fstL M).comp (testSpace hM).subtypeL).codRestrict _ fun x => x.property.2

def grad (hM : Hypersurface M) : testSpace hM →L[ℝ] VectorL2 M :=
  (WithLp.sndL 2 ℝ (ScalarL2 M) (VectorL2 M)).comp (testSpace hM).subtypeL

def inClosure (hM : Hypersurface M) (x : testSpace hM) : graphClosure hM :=
  ⟨x.val, (smoothGraph hM).le_topologicalClosure x.property.1⟩

theorem embed_injective (hM : Hypersurface M) : Injective (embed hM) := by
  intro x y h
  have he : inClosure hM x = inClosure hM y := injective_Jambient hM (congrArg Subtype.val h)
  exact Subtype.ext (congrArg (fun z : graphClosure hM => z.val) he)

theorem represent (hM : Hypersurface M) (x : testSpace hM) :
    ∃ a : E (n+2) → ℝ, ∃ ha : ContDiff ℝ ∞ a, x.val = smoothPair hM a ha :=
  x.property.1

theorem realize (hM : Hypersurface M) (x : centered hM)
    {a : E (n+2) → ℝ} (ha : ContDiff ℝ ∞ a) (hx : surfaceL2 hM a ha.continuous = x.val) :
    ∃ y : testSpace hM, embed hM y = x := by
  have hc : surfaceL2 hM a ha.continuous ∈ centered hM := hx.symm ▸ x.property
  exact ⟨⟨smoothPair hM a ha, ⟨a,ha,rfl⟩, hc⟩, Subtype.ext hx⟩

def B (hM : Hypersurface M) : Regularity.Bilin (testSpace hM) :=
  Regularity.restrictedForm (grad hM) (innerSL ℝ) -
    ((n : ℝ) / 2) • Regularity.restrictedForm (embed hM) (innerSL ℝ)

theorem B_apply (hM : Hypersurface M) (x y : testSpace hM) :
    B hM x y = ⟪grad hM x, grad hM y⟫_ℝ - (n : ℝ) / 2 * ⟪embed hM x, embed hM y⟫_ℝ := rfl

theorem B_symm (hM : Hypersurface M) (x y : testSpace hM) :
    B hM x y = B hM y x := by
  rw [B_apply, B_apply, real_inner_comm (grad hM x), real_inner_comm (embed hM x)]

theorem B_eq (hM : Hypersurface M) {x y : testSpace hM} {a b : E (n+2) → ℝ}
    {ha : ContDiff ℝ ∞ a} {hb : ContDiff ℝ ∞ b}
    (hx : x.val = smoothPair hM a ha) (hy : y.val = smoothPair hM b hb) :
    B hM x y = thresholdForm M a b := by
  change ⟪x.val.snd, y.val.snd⟫_ℝ - (n : ℝ) / 2 * ⟪x.val.fst, y.val.fst⟫_ℝ = _
  rw [hx,hy,smoothPair_snd,smoothPair_snd,smoothPair_fst,smoothPair_fst,
    inner_surfaceGradientL2,inner_surfaceL2]
  rfl

theorem B_norm (hM : Hypersurface M) (x : testSpace hM) :
    ‖x‖ ^ 2 = B hM x x + (1 + (n : ℝ) / 2) * ‖embed hM x‖ ^ 2 := by
  rw [B_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  change ‖x.val‖ ^ 2 = ‖x.val.snd‖ ^ 2 - (n : ℝ) / 2 * ‖x.val.fst‖ ^ 2 +
    (1 + (n : ℝ) / 2) * ‖x.val.fst‖ ^ 2
  rw [WithLp.prod_norm_sq_eq_of_L2]
  ring

theorem repr_mean (hM : Hypersurface M) {x : testSpace hM} {a : E (n+2) → ℝ}
    {ha : ContDiff ℝ ∞ a} (hx : x.val = smoothPair hM a ha) :
    (∫ q, a q ∂surfaceMeasure M) = 0 := by
  refine Eq.trans ?_ (centered_mean hM (embed hM x))
  change _ = ∫ q, x.val.fst q ∂surfaceMeasure M
  rw [hx, smoothPair_fst]
  exact integral_congr_ae (surfaceL2_ae hM a ha.continuous).symm

theorem B_nonneg (hM : Hypersurface M) (hn : 0 < n) (x : testSpace hM) : 0 ≤ B hM x x := by
  obtain ⟨a,ha,hx⟩ := represent hM x
  rw [B_eq hM hx hx]
  exact thresholdForm_nonneg_of_mean_zero (firstRayleighValue_gt_half hM hn).le ha (repr_mean hM hx)

theorem repr_of_value (hM : Hypersurface M) (x : testSpace hM)
    {a : E (n+2) → ℝ} (ha : ContDiff ℝ ∞ a)
    (hx : (embed hM x).val = surfaceL2 hM a ha.continuous) : x.val = smoothPair hM a ha := by
  have he : inClosure hM x = smoothGraphVector hM a ha := injective_Jambient hM hx
  exact congrArg (fun z : graphClosure hM => z.val) he

theorem B_normal_nonneg (hM : Hypersurface M) (hn : 0 < n) (x y : testSpace hM)
    (hxy : IsNormalPair hM (embed hM x).val (embed hM y).val) :
    0 ≤ B hM x y := by
  obtain ⟨a,ha,hx⟩ := represent hM x
  obtain ⟨c,hc⟩ := Separation.exists_global_sides hM hn
  choose F hF hRep using Extension.smooth_harmonicSideJet hM hc ha
  obtain ⟨b,hb,_,hp,_,_,_,hB⟩ := normalPair_reilly_of_ae_valueSlot hM hc ha hF hRep
  change IsNormalPair hM x.val.fst _ at hxy
  rw [hx, smoothPair_fst] at hxy
  have hy := repr_of_value hM y hb (Reciprocal.unique _ _ hxy hp)
  rw [B_eq hM hx hy]
  exact hB

end YauGap.Normal
