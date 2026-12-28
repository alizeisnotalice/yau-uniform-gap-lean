module

public import YauGap.Definitions
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Uniform

/-! # Translations localized by a smooth cutoff -/

@[expose] public noncomputable section

namespace YauGap.Regularity

open Set Function Filter Topology
open scoped ContDiff NNReal

variable {n : ℕ} {M : Set (E (n+2))} {U : Set (E n)} {X : E n → E (n+2)}
    {η : E n → ℝ} {h : E n} {C : ℝ≥0}

/-- Coordinate deformation equal to translation on the plateau of the cutoff. -/
def shift (η : E n → ℝ) (h x : E n) : E n := x + η x • h

@[simp] theorem shift_zero (η : E n → ℝ) : shift η 0 = id := by
  funext x
  simp [shift]

theorem shift_off {x : E n} (hx : x ∉ tsupport η) (h : E n) : shift η h x = x := by
  have hz : η x = 0 := Classical.byContradiction fun hne => hx (subset_tsupport η hne)
  simp [shift, hz]

theorem smooth_shift (hη : ContDiff ℝ ∞ η) (h : E n) :
    ContDiff ℝ ∞ (shift η h) :=
  contDiff_id.add (hη.smul contDiff_const)

theorem smooth_shift_joint (hη : ContDiff ℝ ∞ η) :
    ContDiff ℝ ∞ (fun z : E n × E n => shift η z.1 z.2) :=
  contDiff_snd.add ((hη.comp contDiff_snd).smul contDiff_fst)

theorem embedding_of_small_displacement {g : E n → E n}
    (hg : LipschitzWith C g) (hc : C < 1) :
    IsEmbedding (fun x => x + g x) ∧ Surjective (fun x => x + g x) := by
  have ha := (isometry_id (X := E n)).antilipschitzWith.add_lipschitzWith hg
    (by simpa using hc)
  refine ⟨⟨ha.isInducing (continuous_id.add hg.continuous), ha.injective⟩, ?_⟩
  intro y
  have ht : ContractingWith C (fun x => y - g x) := by
    refine ⟨hc, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    rw [dist_sub_left]
    exact hg.dist_le_mul x z
  let x := ContractingWith.fixedPoint _ ht
  have hx : y - g x = x := ht.fixedPoint_isFixedPt
  exact ⟨x, (sub_eq_iff_eq_add.mp hx).symm⟩

theorem injective_fderiv_of_small_displacement {g : E n → E n}
    (hg : LipschitzWith C g) (hc : C < 1) (hd : Differentiable ℝ g) (x : E n) :
    Injective (fderiv ℝ (fun y => y + g y) x) := by
  have hf : HasFDerivAt (fun y => y + g y)
      (ContinuousLinearMap.id ℝ (E n) + fderiv ℝ g x) x :=
    (hasFDerivAt_id x).add (hd x).hasFDerivAt
  rw [hf.fderiv]
  apply (injective_iff_map_eq_zero _).2
  intro v hv
  change v + fderiv ℝ g x v = 0 at hv
  have hneg : fderiv ℝ g x v = - v := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hv)
  by_contra hn
  have hle := ((fderiv ℝ g x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hg) (norm_nonneg _))
  rw [hneg, norm_neg] at hle
  have hc' : (C : ℝ) < 1 := by exact_mod_cast hc
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) hc').not_ge hle


theorem eventually_shift_regular (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) :
    ∀ᶠ h in 𝓝 (0 : E n), IsEmbedding (shift η h) ∧ Surjective (shift η h) ∧
      ∀ x, Injective (fderiv ℝ (shift η h) x) := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hη (by simp)
  have hsmall : ∀ᶠ h in 𝓝 (0 : E n), L * ‖h‖₊ < 1 := by
    have hcont : Continuous (fun h : E n => L * ‖h‖₊) :=
      continuous_const.mul continuous_nnNorm
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [hsmall] with h hh
  have hg : LipschitzWith (L * ‖h‖₊) (fun x => η x • h) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hxy := hL.dist_le_mul x y
    rw [dist_eq_norm] at hxy
    rw [dist_eq_norm, ← sub_smul, norm_smul, NNReal.coe_mul, coe_nnNorm,
      mul_right_comm (L : ℝ)]
    exact mul_le_mul_of_nonneg_right hxy (norm_nonneg _)
  have he := embedding_of_small_displacement hg hh
  exact ⟨he.1, he.2, injective_fderiv_of_small_displacement hg hh
    ((hη.smul contDiff_const).differentiable (by simp))⟩

theorem shift_image_eq (hs : tsupport η ⊆ U)
    (hi : Injective (shift η h)) (ho : Surjective (shift η h)) : shift η h '' U = U := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_contra hn
    have he : shift η h x = x := hi (shift_off (fun hy => hn (hs hy)) h)
    exact hn (he.symm ▸ hx)
  · intro hy
    obtain ⟨x, rfl⟩ := ho y
    refine ⟨x, ?_, rfl⟩
    by_contra hn
    rw [shift_off (fun hx => hn (hs hx)) h] at hy
    exact hn hy


/-- For all sufficiently small translations this is another chart with
exactly the same image and the same parameter domain. -/
theorem eventually_shift_patch (hX : Patch M U X)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hs : tsupport η ⊆ U) :
    ∀ᶠ h in 𝓝 (0 : E n), Patch M U (X ∘ shift η h) := by
  filter_upwards [eventually_shift_regular hη hc] with h hreg
  have he := shift_image_eq hs hreg.1.injective hreg.2.1
  have hm := mapsTo_iff_image_subset.mpr he.subset
  have hθ := smooth_shift hη h
  refine ⟨hX.1, hX.2.1.comp hθ.contDiffOn hm, ?_, ?_, ?_⟩
  · intro x hx
    have hdx := (hX.2.1.contDiffAt (hX.1.mem_nhds (hm hx))).differentiableAt (by simp)
    rw [fderiv_comp x hdx (hθ.differentiable (by simp) x)]
    exact (hX.2.2.1 _ (hm hx)).comp (hreg.2.2 x)
  · let T : U → U := fun x => ⟨shift η h x, hm x.property⟩
    have hi : IsEmbedding T := IsEmbedding.subtypeVal.of_comp_iff.mp
      (hreg.1.comp IsEmbedding.subtypeVal)
    exact hX.2.2.2.1.comp hi
  · obtain ⟨V, ho, hv⟩ := hX.2.2.2.2
    exact ⟨V, ho, by rw [image_comp, he, hv]⟩

end YauGap.Regularity
