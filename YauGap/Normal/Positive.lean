module

public import YauGap.Normal.Monotone
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Positivity of the normal resolvent on the whole surface space -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped NNReal Topology InnerProductSpace ContDiff

namespace YauGap.Normal

open Resolvent

variable {n : ℕ} {M : Set (E (n+2))}

private def probe (t : ℝ) := -Real.smoothTransition (-t)

private theorem probe_zero {t : ℝ} (ht : 0 ≤ t) : probe t = 0 := by
  rw [probe,Real.smoothTransition.zero_of_nonpos (neg_nonpos.mpr ht),neg_zero]

private theorem probe_neg {t : ℝ} (ht : t < 0) : probe t < 0 :=
  neg_neg_of_pos (Real.smoothTransition.pos_of_pos (neg_pos.mpr ht))

private theorem probe_smooth : ContDiff ℝ ∞ probe :=
  (Real.smoothTransition.contDiff.comp contDiff_id.neg).neg

private theorem probe_mono : Monotone probe :=
  fun _ _ h => neg_le_neg (Real.smoothTransition.monotone (neg_le_neg h))

private theorem probe_lipschitz : ∃ C : ℝ≥0, LipschitzWith C probe := by
  have hd : Continuous (deriv probe) := probe_smooth.continuous_deriv (by simp)
  obtain ⟨K,hK⟩ := (isCompact_Icc : IsCompact (Icc (-1:ℝ) 0)).bddAbove_image
    (f := fun a => ‖deriv probe a‖) hd.norm.continuousOn
  refine ⟨K.toNNReal,lipschitzWith_of_nnNorm_deriv_le (probe_smooth.differentiable (by simp)) ?_⟩
  intro t
  by_cases ht : t ∈ Icc (-1 : ℝ) 0
  · exact NNReal.coe_le_coe.mp ((hK ⟨t,ht,rfl⟩).trans (Real.le_coe_toNNReal _))
  have he : deriv probe t = 0 := by
    rcases not_and_or.mp ht with h | h
    · apply HasDerivAt.deriv
      apply (hasDerivAt_const t (-1 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds (lt_of_not_ge h)] with b hb
      exact congrArg Neg.neg (Real.smoothTransition.one_of_one_le (by
        change b < -1 at hb
        linarith))
    · apply HasDerivAt.deriv
      apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds (lt_of_not_ge h)] with b hb
      exact probe_zero (le_of_lt hb)
  simp [he]

private theorem test_sign {s x y z : ℝ} (hs : 0 < s) (hx : 0 ≤ x)
    (h : y + s*z = x) : 0 ≤ -(z * probe y) ∧ (-(z * probe y) = 0 → 0 ≤ y) := by
  rcases le_or_gt 0 y with hy | hy
  · simp [probe_zero hy,hy]
  have hz : 0 < z := pos_of_mul_pos_right (show 0 < s * z by linarith) hs.le
  have hlt := neg_pos.mpr (mul_neg_of_pos_of_neg hz (probe_neg hy))
  exact ⟨hlt.le,fun h0 => (hlt.ne' h0).elim⟩

theorem fullP_nonneg (hM : Hypersurface M) {s : ℝ} (hs : 0 < s)
    {u : ScalarL2 M} (hu : ∀ᵐ x ∂surfaceMeasure M, 0 ≤ u x) :
    ∀ᵐ x ∂surfaceMeasure M, 0 ≤ fullP hM s u x := by
  obtain ⟨C,hL⟩ := probe_lipschitz
  have h0 : probe 0 = 0 := probe_zero le_rfl
  let v := fullP hM s u
  let q := fullFlux hM s u
  let z := hL.compLp h0 v
  have hv : v + s • q = u := full_split hM s u
  have ht : 0 ≤ ⟪q,z⟫_ℝ :=
    monotone_test hM (fullP_graph hM hs u) probe_smooth probe_mono hL h0
  let F := fun x => -⟪q x, z x⟫_ℝ
  have hi : Integrable F (surfaceMeasure M) := (L2.integrable_inner (𝕜 := ℝ) q z).neg
  have ha : ∀ᵐ x ∂surfaceMeasure M, 0 ≤ F x ∧ (F x = 0 → 0 ≤ v x) := by
    have hve := Lp.coeFn_add v (s • q)
    rw [hv] at hve
    filter_upwards [hu,hve,Lp.coeFn_smul s q,hL.coeFn_compLp h0 v] with x hx he hq hz
    change z x = probe (v x) at hz
    change u x = v x + (s • q) x at he
    rw [hq,Pi.smul_apply,smul_eq_mul] at he
    unfold F
    rw [hz,Real.inner_apply]
    exact test_sign hs hx he.symm
  have hnn : 0 ≤ᵐ[surfaceMeasure M] F := ha.mono fun _ h => h.1
  have he : (∫ x, F x ∂surfaceMeasure M) = 0 := by
    apply le_antisymm _ (integral_nonneg_of_ae hnn)
    unfold F
    rw [integral_neg,← L2.inner_def]
    exact neg_nonpos.mpr ht
  filter_upwards [ha,(integral_eq_zero_iff_of_nonneg_ae hnn hi).mp he] with x hx heq
  exact hx.2 heq

theorem fullP_mono (hM : Hypersurface M) {s : ℝ} (hs : 0 < s)
    {u v : ScalarL2 M} (h : ∀ᵐ x ∂surfaceMeasure M, u x ≤ v x) :
    ∀ᵐ x ∂surfaceMeasure M, fullP hM s u x ≤ fullP hM s v x := by
  have huv : ∀ᵐ x ∂surfaceMeasure M, 0 ≤ (v-u) x := by
    filter_upwards [h,Lp.coeFn_sub v u] with x hx he
    rw [he,Pi.sub_apply]
    exact sub_nonneg.mpr hx
  have hp := fullP_nonneg hM hs huv
  rw [map_sub] at hp
  filter_upwards [hp,Lp.coeFn_sub (fullP hM s v) (fullP hM s u)] with x hx he
  rw [he,Pi.sub_apply] at hx
  exact sub_nonneg.mp hx

end YauGap.Normal
