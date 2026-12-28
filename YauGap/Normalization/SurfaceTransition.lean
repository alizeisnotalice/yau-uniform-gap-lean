module

public import YauGap.Normalization.MaskTransition
public import YauGap.Normal.ProbabilityJoint

/-! # Connecting masked reflection estimates to the actual two-sided normal operator -/

@[expose] public noncomputable section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory
open MeasureTheory Set

namespace YauGap.Normalization

open Intrinsic Normal Resolvent

variable {n : ℕ} {M : Set (E (n+2))}

theorem exists_surface_reflection_pair (hM : Hypersurface M) {s : ℝ} (hs : 0 < s) :
    ∃ π₁ π₂ : Measure (E (n+2) × E (n+2)),
      SymmetricCoupling (areaProbability M) π₁ ∧ SymmetricCoupling (areaProbability M) π₂ ∧
      ∀ (f g : E (n+2) → ℝ) (hf : Continuous f) (hg : Continuous g),
        reflectionPair (areaProbability M) π₁ π₂ f g =
          ⟪reflection hM s (surfaceL2 hM f hf), reflection hM s (surfaceL2 hM g hg)⟫_ℝ /
            area M := by
  let P := fullP hM s
  have hP : Markov hM P := fullP_markov hM hs
  obtain ⟨π₁,_,hfst₁,hsnd₁,hswap₁,hπ₁⟩ := hP.probability_joint
  obtain ⟨π₂,_,hfst₂,hsnd₂,hswap₂,hπ₂⟩ := hP.square.probability_joint
  refine ⟨π₁,π₂,⟨hfst₁,hsnd₁,hswap₁⟩,⟨hfst₂,hsnd₂,hswap₂⟩,?_⟩
  intro f g hf hg
  let x := surfaceL2 hM f hf
  let y := surfaceL2 hM g hg
  have hx : x =ᵐ[surfaceMeasure M] f := surfaceL2_ae hM f hf
  have hy : y =ᵐ[surfaceMeasure M] g := surfaceL2_ae hM g hg
  have hmass : (∫ z, f z*g z ∂areaProbability M) = ⟪x,y⟫_ℝ/area M := by
    rw [integral_areaProbability hM,inner_surfaceL2]
    rfl
  have h₁ := hπ₁ x y f g hx hy
  have h₂ := hπ₂ x y f g hx hy
  change reflectionPair (areaProbability M) π₁ π₂ f g =
    ⟪(2:ℝ) • P x-x,(2:ℝ) • P y-y⟫_ℝ/area M
  rw [reflectionPair,hmass,transitionPair,transitionPair,h₁,h₂]
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_right,real_inner_smul_left,
    hP.symm,ContinuousLinearMap.comp_apply]
  ring

/-- The concrete sum of masked reflection squares is bounded by the
unlocalized reflection square times (6L), and the transition error. -/
theorem surface_reflection_mask_bound (hM : Hypersurface M) {s : ℝ} (hs : 0 < s)
    {u : E (n+2) → ℝ} (hu : ContDiff ℝ ∞ u)
    (h₂ : (∫ x, (u x)^2 ∂areaProbability M) = 1)
    {L : ℕ} (hL : 0 < L) (F : Finset ℤ) {D : ℝ} (hD : 0 ≤ D)
    (hχ : ∀ y, |deriv amplitudeBump y| ≤ D) :
    let R := reflection hM s
    let m := fun j x => u x*logarithmicMask L j (u x)
    let hm := fun j => hu.mul ((logarithmicMask_smooth hL j).comp hu)
    (∑ j ∈ F, ‖R (surfaceL2 hM (m j) (hm j).continuous)‖^2/area M) ≤
      6*(L:ℝ)*(‖R (surfaceL2 hM u hu.continuous)‖/Real.sqrt (area M)) +
        16*((6*D^2/(Real.log 2)^2)/(L:ℝ)) := by
  let R := reflection hM s
  let v := surfaceL2 hM u hu.continuous
  let S := fun x => u x * maskSquareSum L F (u x)
  have hS : ContDiff ℝ ∞ (maskSquareSum L F) := by
    unfold maskSquareSum
    exact ContDiff.sum (fun j _ => (logarithmicMask_smooth hL j).pow 2)
  let hvS := hu.mul (hS.comp hu)
  let w := surfaceL2 hM S hvS.continuous
  have hA := area_pos hM
  have hu₂ : Integrable (fun x => (u x)^2) (areaProbability M) :=
    (surface_integrable_of_continuousOn hM (hu.continuous.pow 2).continuousOn).smul_measure
      ENNReal.ofReal_ne_top
  obtain ⟨π₁,π₂,h₁,h₂',hp⟩ := exists_surface_reflection_pair hM hs
  have hb := reflection_mask_bound h₁ h₂' hu.continuous.measurable hu₂ h₂ hL F hD hχ
  simp only [show ∀ j, Continuous (fun x => u x*logarithmicMask L j (u x)) from
    fun j => (hu.mul ((logarithmicMask_smooth hL j).comp hu)).continuous,
    hp, real_inner_self_eq_norm_sq] at hb
  rw [hp S u hvS.continuous hu.continuous] at hb
  have hm : surfaceMass M u = area M := by
    have he := integral_areaProbability hM (fun x => (u x)^2)
    rw [h₂] at he
    exact ((eq_div_iff hA.ne').mp he).symm.trans (one_mul _)
  have hw : ‖w‖ ≤ 6*(L:ℝ)*Real.sqrt (area M) := by
    have hmass : surfaceMass M S ≤ (6*(L:ℝ))^2 * surfaceMass M u := by
      unfold surfaceMass
      rw [← integral_const_mul]
      have hI : Integrable (fun x => (u x)^2) (surfaceMeasure M) :=
        surface_integrable_of_continuousOn hM (hu.continuous.pow 2).continuousOn
      apply integral_mono (surface_integrable_of_continuousOn hM
        (hvS.continuous.pow 2).continuousOn) (hI.const_mul _)
      intro x
      have h₀ : 0 ≤ maskSquareSum L F (u x) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h₁ : maskSquareSum L F (u x) ≤ 6*(L:ℝ) :=
        (logarithmicMask_square_bounds hL F (u x) hD hχ).1
      change (u x * maskSquareSum L F (u x))^2 ≤ (6*(L:ℝ))^2 * (u x)^2
      rw [mul_pow,mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ h₁ 2) (sq_nonneg _)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    change ‖surfaceL2 hM S hvS.continuous‖^2 ≤ _
    rw [surfaceL2_norm_sq hM (f := S) hvS.continuous,mul_pow,Real.sq_sqrt hA.le]
    rwa [hm] at hmass
  have hC : ⟪R w,R v⟫_ℝ/area M ≤
      6*(L:ℝ)*(‖R v‖/Real.sqrt (area M)) := by
    refine (div_le_div_of_nonneg_right
      ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((Normal.reflection_contract hM hs w).trans hw) (norm_nonneg _))) hA.le).trans_eq ?_
    have hs' := Real.sqrt_pos.mpr hA
    field_simp
    rw [Real.sq_sqrt hA.le]
    ring
  exact hb.trans (add_le_add_left hC _)

end YauGap.Normalization
