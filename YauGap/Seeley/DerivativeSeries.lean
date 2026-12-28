module

public import YauGap.Seeley.Continuity
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! # Differentiating the reflection series

Composition with the tangential projection retains the weight index.
Composition with the normal projection increments it by one.
-/

@[expose] public noncomputable section

open Filter Set Function
open scoped ContDiff Topology

namespace YauGap.Seeley

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E (n+1) → F} {g : E (n+1) → E (n+1) →L[ℝ] F}
  {i : Fin (n+1)} {b : Bool} {x : E (n+1)}

def pre (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E (n+1) →L[ℝ] E (n+1)) :
    (E (n+1) →L[ℝ] F) →L[ℝ] E (n+1) →L[ℝ] F :=
  (ContinuousLinearMap.compL ℝ (E (n+1)) (E (n+1)) F).flip A

theorem pre_sum (i : Fin (n+1)) (L : E (n+1) →L[ℝ] F) :
    pre F (parallel i) L + pre F (normal i) L = L := by
  ext y
  change L (y - normal i y) + L (normal i y) = L y
  rw [map_sub, sub_add_cancel]

def derivTerm (i : Fin (n+1)) (m : ℕ) (g : E (n+1) → E (n+1) →L[ℝ] F)
    (j : Index) (x : E (n+1)) : E (n+1) →L[ℝ] F :=
  coeff m j • (g (reflect i (scale j) x)).comp (reflect i (scale j))

theorem derivTerm_eq (m : ℕ) (j : Index) :
    derivTerm i m g j x =
      pre F (parallel i) (coeff m j • g (reflect i (scale j) x)) +
      pre F (normal i) (coeff (m+1) j • g (reflect i (scale j) x)) := by
  let L := g (reflect i (scale j) x)
  ext y
  change coeff m j • L (parallel i y + scale j • normal i y) =
    coeff m j • L (parallel i y) + coeff (m+1) j • L (normal i y)
  rw [map_add, map_smul, smul_add, smul_smul, coeff_succ]

theorem derivTerm_bound (m : ℕ) (hg : ContinuousOn g (side i b)) (hc : HasCompactSupport g) :
    ∃ u : Index → ℝ, Summable u ∧
      ∀ j y, y ∈ interior (side i (!b)) → ‖derivTerm i m g j y‖ ≤ u j := by
  obtain ⟨C,_,hC⟩ := exists_bound hg hc
  let A := pre F (parallel i)
  let B := pre F (normal i)
  refine ⟨_, (((coeff_summable m).norm.mul_right C).mul_left ‖A‖).add
    (((coeff_summable (m+1)).norm.mul_right C).mul_left ‖B‖), ?_⟩
  intro j y hy
  have hy' := hC _ (reflect_maps i b (scale_neg j) (interior_subset hy))
  rw [derivTerm_eq]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (A.le_opNorm _).trans
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy' (norm_nonneg _)) (norm_nonneg _)
  · apply (B.le_opNorm _).trans
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy' (norm_nonneg _)) (norm_nonneg _)

def derivExtension (i : Fin (n+1)) (b : Bool) (m : ℕ)
    (g : E (n+1) → E (n+1) →L[ℝ] F) (x : E (n+1)) : E (n+1) →L[ℝ] F :=
  pre F (parallel i) (extend i b m g x) + pre F (normal i) (extend i b (m+1) g x)

variable [CompleteSpace F]

theorem derivTerm_tsum (m : ℕ) (hg : ContinuousOn g (side i b)) (hc : HasCompactSupport g)
    (hx : x ∈ side i (!b)) : ∑' j, derivTerm i m g j x = derivExtension i b m g x := by
  have ha := (pre F (parallel i)).hasSum (reflected_summable m hg hc hx).hasSum
  have hb := (pre F (normal i)).hasSum (reflected_summable (m+1) hg hc hx).hasSum
  simp only [derivTerm_eq, derivExtension, extend_eq_reflected m g hx, extend_eq_reflected (m+1) g hx]
  exact (ha.add hb).tsum_eq

theorem interior_derivative (m : ℕ) (hf : ContinuousOn f (side i b)) (hc : HasCompactSupport f)
    (hg : ContinuousOn g (side i b)) (hd : HasCompactSupport g)
    (hder : ∀ y ∈ side i b, HasFDerivWithinAt f (g y) (side i b) y)
    (hx : x ∈ interior (side i (!b))) :
    HasFDerivAt (extend i b m f) (derivExtension i b m g x) x := by
  obtain ⟨u, hu, hle⟩ := derivTerm_bound m hg hd
  have hdiff (j : Index) (y) (hy : y ∈ interior (side i (!b))) :
      HasFDerivAt (fun z => coeff m j • f (reflect i (scale j) z)) (derivTerm i m g j y) y := by
    have hm := reflect_maps_interior i b (scale_neg j) hy
    have ha := (hder _ (interior_subset hm)).hasFDerivAt (mem_interior_iff_mem_nhds.mp hm)
    exact (ha.comp y (reflect i (scale j)).hasFDerivAt).const_smul (coeff m j)
  have hr := hasFDerivAt_tsum_of_isPreconnected hu isOpen_interior
    (side_convex i (!b)).interior.isPreconnected hdiff hle hx
    (reflected_summable m hf hc (interior_subset hx)) hx
  rw [derivTerm_tsum m hg hd (interior_subset hx)] at hr
  have hmem : ∀ᶠ y in 𝓝 x, y ∈ side i (!b) := mem_interior_iff_mem_nhds.mp hx
  exact hr.congr_of_eventuallyEq (hmem.mono fun _ hy => extend_eq_reflected m f hy)

end YauGap.Seeley
