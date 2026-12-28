module

public import YauGap.Regularity.Coefficients
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Uniform ellipticity on a fixed compact part of a regular chart -/

@[expose] public noncomputable section

namespace YauGap.Regularity

open Geometry Green Set Metric
open scoped ContDiff Topology InnerProductSpace Matrix

variable {n : ℕ} {M : Set (E (n+2))} {U K : Set (E n)} {X : E n → E (n+2)}
    {x : E n}

/-- With a positive mass term, the quadratic form controls the whole first jet. -/
theorem jetPairing_minus_one (X : E n → E (n+2)) (x : E n) (p : Jet n) :
    jetPairing X (-1) x p p =
      Area.jacobian X x * (star (fun i => derivativeSlot i p) ⬝ᵥ
        ((metric X x)⁻¹ *ᵥ (fun i => derivativeSlot i p)) + (valueSlot p) ^ 2) := by
  simp only [jetPairing, leading, zeroth, Matrix.mulVec, dotProduct, Pi.star_apply,
    star_trivial, mul_add, Finset.mul_sum]
  rw [sub_eq_add_neg]
  apply congrArg₂ (· + ·)
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · ring

theorem jet_eq_zero (p : Jet n) (hv : (fun i => derivativeSlot i p) = 0)
    (ha : valueSlot p = 0) : p = 0 := by
  have h : p.snd = 0 := by
    ext i
    have hi := congrFun hv i
    change ⟪coordinateVector i, p.snd⟫_ℝ = 0 at hi
    rw [coordinateVector, EuclideanSpace.basisFun_inner] at hi
    exact hi
  apply (WithLp.equiv 2 _).injective
  exact Prod.ext ha h

theorem jetPairing_pos (hX : Patch M U X) (hx : x ∈ U) {p : Jet n} (hp : p ≠ 0) :
    0 < jetPairing X (-1) x p p := by
  have hm : (metric X x).PosDef := localGram_posDef (hX.2.2.1 x hx)
  have hj : 0 < Area.jacobian X x := Real.sqrt_pos.mpr hm.det_pos
  rw [jetPairing_minus_one]
  apply mul_pos hj
  by_cases hv : (fun i => derivativeSlot i p) = 0
  · have hv' : valueSlot p ≠ 0 := fun ha => hp (jet_eq_zero p hv ha)
    exact add_pos_of_nonneg_of_pos (hm.inv.posSemidef.dotProduct_mulVec_nonneg _)
      (sq_pos_of_ne_zero hv')
  · exact add_pos_of_pos_of_nonneg (hm.inv.dotProduct_mulVec_pos hv) (sq_nonneg _)

theorem jetPairing_smul (X : E n → E (n+2)) (a : ℝ) (x : E n) (p : Jet n) (t : ℝ) :
    jetPairing X a x (t • p) (t • p) = t ^ 2 * jetPairing X a x p p := by
  simp only [jetPairing, map_smul, smul_eq_mul, mul_sub, Finset.mul_sum]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_) ?_ <;> ring


theorem continuousOn_jetPairing (hX : Patch M U X) (hk : K ⊆ U) (a : ℝ) (S : Set (Jet n)) :
    ContinuousOn (fun z : E n × Jet n => jetPairing X a z.1 z.2 z.2) (K ×ˢ S) := by
  have hlin (L : Jet n →L[ℝ] ℝ) : ContinuousOn (fun z : E n × Jet n => L z.2) (K ×ˢ S) :=
    (L.continuous.comp continuous_snd).continuousOn
  have hl (i j) : ContinuousOn (fun z : E n × Jet n => leading X i j z.1) (K ×ˢ S) :=
    fun _ hz => ((smooth_leading hX (hk hz.1) i j).continuousAt.comp
      continuousAt_fst).continuousWithinAt
  have hz : ContinuousOn (fun z : E n × Jet n => zeroth X a z.1) (K ×ˢ S) :=
    fun _ hs => ((smooth_zeroth hX (hk hs.1) a).continuousAt.comp
      continuousAt_fst).continuousWithinAt
  unfold jetPairing
  apply ContinuousOn.sub
  · exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((hl i j).mul (hlin (derivativeSlot j))).mul (hlin (derivativeSlot i))
  · exact (hz.mul (hlin valueSlot)).mul (hlin valueSlot)

/-- The constant depends on the compact parameter set and on its chart. -/
theorem jet_ellipticity (hX : Patch M U X) (hc : IsCompact K) (hk : K ⊆ U) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K, ∀ p : Jet n, d * ‖p‖ ^ 2 ≤ jetPairing X (-1) x p p := by
  let S := K ×ˢ sphere (0 : Jet n) 1
  have hS : IsCompact S := hc.prod (isCompact_sphere _ _)
  have he (z : E n × Jet n) (hz : z ∈ S) : 0 < jetPairing X (-1) z.1 z.2 z.2 := by
    apply jetPairing_pos hX (hk hz.1)
    exact ne_of_mem_sphere hz.2 one_ne_zero
  obtain ⟨d, hd, hlow⟩ : ∃ d : ℝ, 0 < d ∧
      ∀ z ∈ S, d ≤ jetPairing X (-1) z.1 z.2 z.2 := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨z, hz, hm⟩ := hS.exists_isMinOn h (continuousOn_jetPairing hX hk (-1) (sphere 0 1))
    exact ⟨_, he z hz, fun _ hw => hm hw⟩
  refine ⟨d, hd, fun x hx p => ?_⟩
  by_cases hp : p = 0
  · simp [hp, jetPairing]
  have hnorm := norm_pos_iff.mpr hp
  have hs : ‖p‖⁻¹ • p ∈ sphere (0 : Jet n) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_nonneg hnorm.le, inv_mul_cancel₀ hnorm.ne']
  have h := hlow (x, ‖p‖⁻¹ • p) ⟨hx, hs⟩
  change d ≤ jetPairing X (-1) x (‖p‖⁻¹ • p) (‖p‖⁻¹ • p) at h
  rw [jetPairing_smul, inv_pow, ← div_eq_inv_mul] at h
  exact (le_div_iff₀ (sq_pos_of_pos hnorm)).mp h

end YauGap.Regularity
