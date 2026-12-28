module

public import YauGap.Harmonic.TangentialDistribution
public import YauGap.Limit.SupportedHelmholtzEquation
public import YauGap.Limit.SupportedHelmholtzNormal
public import YauGap.Limit.SupportedHelmholtzTangential
public import YauGap.Harmonic.BoundarySobolev
public import YauGap.Regularity.Ellipticity

/-! # Recovery of every normal derivative on a smaller half-ball -/

@[expose] public noncomputable section

open scoped BigOperators ContDiff Distributions MeasureTheory Topology Matrix
open Filter Function MeasureTheory Set TopologicalSpace Metric

namespace YauGap.Limit

open Geometry Green Regularity Extension Harmonic

variable {n : ℕ} {M : Set (E ((n+1)+2))} {U : Set (E (n+1))}
    {X : E (n+1) → E ((n+1)+2)} {i : Fin (n+1)} {b : Bool} {c : E (n+1)} {r : ℝ}

/-- The tangential elliptic perturbation controls every weak derivative in the half-ball,
including arbitrarily many derivatives in the normal direction. -/
theorem normalL2_weakHelmholtz_halfBall (hX : Patch M U X) (hr : 0 < r) (hU : closedBall c r ⊆ U)
    {s : ℕ → E (n+1) → ℝ}
    (hs : ∀ j x, x ∈ halfBall i b c r → ContDiffAt ℝ ∞ (s j) x)
    {p : E n → JetSpace (halfBall i b c r)} (hp : TangentialMotion i b c r p)
    (hlim : Tendsto (fun j => jetL2 (halfBall i b c r) (s j)) atTop (𝓝 (p 0)))
     {lam:ℝ} (hweak : ∀ z : variations (halfBall i b c r), helmholtz (halfBall i b c r) X lam (p 0) z.val = 0) :
    ∀ k, NormalL2 volume (range (coordinateFaceLinear i)) (coordinateVector i) k
      (jetDistribution (W := boundarySobolevRegion i b c r) valueSlot (p 0)) := by
  let K := halfBall i b c r
  let W := boundarySobolevRegion i b c r
  let A := coordinateFaceLinear i
  let η : ContDiffBump c := ⟨r/4, r/2, by positivity, by linarith⟩
  have hKW : (W : Set (E (n+1))) ⊆ interior K := inter_subset_right
  have hW : IsCompact (closure (W : Set (E (n+1)))) :=
    (isCompact_closedBall c r).closure_of_subset
      (hKW.trans (interior_subset.trans (halfBall_subset i b c r)))
  have hη : ∀ x ∈ W, η x = 1 := fun x hx =>
    η.one_of_mem_closedBall (ball_subset_closedBall hx.1)
  have hηU : tsupport (η : E (n+1) → ℝ) ⊆ U := by
    rw [η.tsupport_eq]
    exact (closedBall_subset_closedBall (by change r/2 ≤ r; linarith)).trans hU
  let a (j k : Fin (n+1)) : E (n+1) → ℝ := fun x => η x * leading X j k x
  let invA : E (n+1) → ℝ := fun x => η x * (leading X i i x)⁻¹
  have ha (j k : Fin (n+1)) : ContDiff ℝ ∞ (a j k) :=
    contDiff_mul_of_tsupport η.contDiff fun x hx => smooth_leading hX (hηU hx) j k
  have hdiag {x : E (n+1)} (hx : x ∈ U) : 0 < leading X i i x := by
    have hm : (metric X x).PosDef := localGram_posDef (hX.2.2.1 x hx)
    exact mul_pos (Real.sqrt_pos.mpr hm.det_pos) hm.inv.diag_pos
  have hinv : ContDiff ℝ ∞ invA :=
    contDiff_mul_of_tsupport η.contDiff fun x hx =>
      (contDiffAt_inv ℝ (hdiag (hηU hx)).ne').comp x (smooth_leading hX (hηU hx) i i)
  have hall : EqOn (a i i * invA) 1 W := by
    intro x hx
    change (η x * leading X i i x) * (η x * (leading X i i x)⁻¹) = 1
    rw [hη x hx, one_mul, one_mul, mul_inv_cancel₀ (hdiag (hU
      (halfBall_subset i b c r (interior_subset (hKW hx))))).ne']
  have heq (j k : Fin (n+1)) : EqOn (a j k) (leading X j k) W := fun x hx => by
    simp only [a, hη x hx, one_mul]
  have hRepr (L : Jet (n+1) →L[ℝ] ℝ) : JetTestMotion W A L p :=
    jetTestMotion_of_ae L (hKW.trans interior_subset) hp.1
      (hp.2.mono fun h hh => hh.mono fun x hx hxW => hx hxW.1)
  have ht (j : Fin (n+1)) (hj : j ≠ i) : coordinateVector j ∈ range A := by
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    exact ⟨coordinateVector l, coordinateFaceLinear_coordinateVector i l⟩
  have hν : TangentialL2 volume (range A)
      (distributionDerivative (coordinateVector i) (jetDistribution (W := W) valueSlot (p 0))) := by
    rw [distributionDerivative_jetDistribution (hKW.trans interior_subset) hs hlim]
    exact (hRepr (derivativeSlot i)).tangentialL2
  let d:E (n+1)→ℝ:=fun x=>η x*zeroth X lam x
  have hd:ContDiff ℝ ∞ d:=contDiff_mul_of_tsupport η.contDiff (fun x hx=>smooth_zeroth hX (hηU hx) lam)
  have hde:EqOn d (zeroth X lam) W:=fun x hx=>by simp only[d,hη x hx,one_mul]
  exact normalL2_of_helmholtz_form hW coordinateVector i (range A) ht _
    (hRepr valueSlot).tangentialL2 hν a ha invA hinv hall d hd
    (weakHelmholtz_distribution_divergence hX ((halfBall_subset i b c r).trans hU) hKW hs hlim hweak a ha heq d hd hde)

end YauGap.Limit
