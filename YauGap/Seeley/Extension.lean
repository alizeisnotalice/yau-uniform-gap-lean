module

public import YauGap.Seeley.DerivativeSeries

/-! # Smooth continuation through the hyperplane -/

@[expose] public noncomputable section

open Filter Set Function
open scoped ContDiff Topology

namespace YauGap.Seeley

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f : E (n+1) → F} {g : E (n+1) → E (n+1) →L[ℝ] F} {i : Fin (n+1)} {b : Bool}

/-- The derivatives computed in the two interiors both extend to this derivative
on the interface. The moment conditions ensure the two values coincide. -/
theorem derivative_extension (m : ℕ) (hf : ContinuousOn f (side i b)) (hc : HasCompactSupport f)
    (hg : ContinuousOn g (side i b)) (hd : HasCompactSupport g)
    (hder : ∀ y ∈ side i b, HasFDerivWithinAt f (g y) (side i b) y) (x : E (n+1)) :
    HasFDerivAt (extend i b m f) (derivExtension i b m g x) x := by
  have hpos : HasFDerivWithinAt (extend i b m f) (derivExtension i b m g x) (side i b) x := by
    by_cases hx : x ∈ side i b
    · rw [derivExtension, extend_eq m g hx, extend_eq (m+1) g hx, pre_sum]
      exact (hder _ hx).congr' (extend_eq m f) hx
    · exact .of_notMem_closure (by rwa [(side_closed i b).closure_eq])
  have hcont : Continuous (derivExtension i b m g) :=
    ((pre F (parallel i)).continuous.comp (continuous_extend m hg hd)).add
      ((pre F (normal i)).continuous.comp (continuous_extend (m+1) hg hd))
  have hneg : HasFDerivWithinAt (extend i b m f) (derivExtension i b m g x) (side i (!b)) x := by
    have h := fun y hy => interior_derivative m hf hc hg hd hder (x := y) hy
    rw [← side_closure i (!b)]
    refine hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (h y hy).differentiableAt.differentiableWithinAt)
      (side_convex i (!b)).interior isOpen_interior
      (fun y _ => (continuous_extend m hf hc).continuousWithinAt) ?_
    apply (hcont.tendsto x |>.mono_left nhdsWithin_le_nhds).congr'
    exact eventually_mem_nhdsWithin.mono fun y hy => (h y hy).fderiv.symm
  have h := hpos.union hneg
  rwa [side_union, hasFDerivWithinAt_univ] at h

theorem smooth_extend_nat (k m : ℕ) (hf : ContDiffOn ℝ ∞ f (side i b))
    (hc : HasCompactSupport f) : ContDiff ℝ k (extend i b m f) := by
  induction k generalizing F m with
  | zero => exact contDiff_zero.mpr (continuous_extend m hf.continuousOn hc)
  | succ k ih =>
    let g := fderivWithin ℝ f (side i b)
    obtain ⟨hd,hg⟩ := (contDiffOn_infty_iff_fderivWithin (side_uniqueDiffOn i b)).mp hf
    have hs : HasCompactSupport g := support_deriv hc _
    have h := derivative_extension m hf.continuousOn hc hg.continuousOn hs
      (fun y hy => (hd y hy).hasFDerivWithinAt)
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (h x).differentiableAt, fun he => by simp at he, ?_⟩
    have he : fderiv ℝ (extend i b m f) = derivExtension i b m g :=
      funext fun x => (h x).fderiv
    rw [he]
    exact ((pre F (parallel i)).contDiff.comp (ih m hg hs)).add
      ((pre F (normal i)).contDiff.comp (ih (m+1) hg hs))

theorem exists_extension (i : Fin (n+1)) (b : Bool)
    (hf : ContDiffOn ℝ ∞ f {x | x i ∈ Extension.ray b}) (hc : HasCompactSupport f) :
    ∃ g : E (n+1) → F, ContDiff ℝ ∞ g ∧ EqOn g f {x | x i ∈ Extension.ray b} := by
  exact ⟨extend i b 0 f, contDiff_infty.mpr (fun k =>
    smooth_extend_nat (i := i) (b := b) k 0 hf hc), extend_eq (i := i) (b := b) 0 f⟩

end YauGap.Seeley
