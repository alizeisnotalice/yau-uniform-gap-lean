module

public import YauGap.Frequency.Statement
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Weighted distances and admissible contacts

The estimates hold in any metric space. In the sphere the ambient metric in
this argument is chord distance. Rotating a test point preserves applicability
whenever the same two distance conditions hold at its image. -/

@[expose] public noncomputable section
open Set

namespace YauGap

namespace Contacts

variable {X : Type*} [MetricSpace X]

section
-- Preserve the exact numeral evidence of the original statement file.
attribute [local instance 2000] YauGap.Frequency.Selected._proof_2

/-- The closed set over which the weighted distance is minimized. -/
def competitors (M : Set X) (v : X → ℝ) : Set X := M ∩ v ⁻¹' Ici (1 / 4)

end

/-- The cost of a single chord in Section 4. -/
def cost (v : X → ℝ) (L : ℝ) (x y : X) : ℝ :=
  dist x y * Real.exp (L * (1 - v y ^ 2))

/-- Weighted distance, used where the competitor set is nonempty. -/
def distance (M : Set X) (v : X → ℝ) (L : ℝ) (x : X) : ℝ :=
  sInf (cost v L x '' competitors M v)

theorem minimum {M : Set X} {v : X → ℝ} (hM : IsCompact M) (hv : ContinuousOn v M)
    (hne : (competitors M v).Nonempty) (L : ℝ) (x : X) :
    ∃ y ∈ competitors M v, distance M v L x = cost v L x y ∧
      ∀ z ∈ competitors M v, cost v L x y ≤ cost v L x z := by
  have hK : IsCompact (competitors M v) :=
    hM.of_isClosed_subset (hv.preimage_isClosed_of_isClosed hM.isClosed isClosed_Ici)
      inter_subset_left
  have hw : ContinuousOn (fun y => L * (1 - v y ^ 2)) M :=
    continuousOn_const.mul (continuousOn_const.sub (hv.pow 2))
  have hcost : ContinuousOn (cost v L x) M :=
    ((continuous_const (y := x)).dist continuous_id).continuousOn.mul
      (Real.continuous_exp.comp_continuousOn hw)
  exact hK.exists_sInf_image_eq_and_le hne (hcost.mono inter_subset_left)

theorem distance_sub_le {M : Set X} {v : X → ℝ} {L : ℝ}
    (hM : IsCompact M) (hv : ContinuousOn v M)
    (hne : (competitors M v).Nonempty) (hL : 0 ≤ L) (x z : X) :
    distance M v L x - distance M v L z ≤ Real.exp L * dist x z := by
  obtain ⟨y, hy, hzy, _⟩ := minimum hM hv hne L z
  obtain ⟨t, _, hxt, ht⟩ := minimum hM hv hne L x
  have hw : Real.exp (L * (1 - v y ^ 2)) ≤ Real.exp L :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hL (sq_nonneg (v y))])
  rw [hzy, hxt]
  refine (sub_le_sub (ht y hy) (le_refl (cost v L z y))).trans ?_
  unfold cost
  rw [← sub_mul, mul_comm (Real.exp L)]
  exact (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr (dist_triangle x z y))
    (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_left hw dist_nonneg)

/-- The chord Lipschitz assertion of Lemma 4.4. -/
theorem distance_lipschitz {M : Set X} {v : X → ℝ} {L : ℝ}
    (hM : IsCompact M) (hv : ContinuousOn v M)
    (hne : (competitors M v).Nonempty) (hL : 0 ≤ L) (x z : X) :
    |distance M v L x - distance M v L z| ≤ Real.exp L * dist x z := by
  rw [abs_le]
  exact ⟨by simpa [dist_comm z x] using neg_le_neg (distance_sub_le hM hv hne hL z x),
    distance_sub_le hM hv hne hL x z⟩

/-- An explicit choice of a large weight excludes the rim level. -/
theorem exclude_rim {c C L : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hL : 16 * (1 + C / c) ≤ L) :
    C * Real.exp (3 * L / 4) < c * Real.exp (L * (1 - (1 / 4 : ℝ)^2)) := by
  have hratio := div_pos hC hc
  have h : C / c < Real.exp (3 * L / 16) := by
    linarith only [hL, hratio, Real.add_one_le_exp (3 * L / 16)]
  have h' : C < c * Real.exp (3 * L / 16) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp h
  refine (mul_lt_mul_of_pos_right h' (Real.exp_pos _)).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem chord_le_cost {v : X → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (x y : X) (hyl : 1 / 4 ≤ v y) (hyu : v y ≤ 1) :
    dist x y ≤ cost v L x y :=
  le_mul_of_one_le_right dist_nonneg
    (Real.one_le_exp_iff.mpr (mul_nonneg hL (by nlinarith only [hyl, hyu])))


/-- Contact conclusions in Corollary 4.5. The same choice of L works at all
centers and scales, including rotated points. The last implication controls
every contact length for any given small-chord threshold. -/
theorem admissible_contacts {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L ≥ L₀, ∀ (M : Set X) (v : X → ℝ) (x : X) (d : ℝ),
      IsCompact M → ContinuousOn v M → (∀ y ∈ M, v y ≤ 1) → 0 < d →
      (∀ y ∈ M, 0 < v y → c * d ≤ dist x y) →
      (∃ z ∈ M, 1 / 2 ≤ v z ∧ dist x z ≤ C * d) →
      (∃ y ∈ competitors M v, distance M v L x = cost v L x y) ∧
      c * d ≤ distance M v L x ∧ distance M v L x ≤ C * Real.exp (3 * L / 4) * d ∧
      ∀ y ∈ competitors M v, distance M v L x = cost v L x y →
        1 / 4 < v y ∧ dist x y ≤ C * Real.exp (3 * L / 4) * d ∧
        ∀ δ : ℝ, d < δ / (C * Real.exp (3 * L / 4)) → dist x y < δ := by
  refine ⟨16 * (1 + C / c), by positivity, ?_⟩
  rintro L hL M v x d hM hv hu hd hfar ⟨z, hz, hzv, hzd⟩
  have hL' : 0 ≤ L := le_trans (by positivity) hL
  have hzK : z ∈ competitors M v := ⟨hz, show 1 / 4 ≤ v z by linarith⟩
  obtain ⟨t, ht, htD, htmin⟩ := minimum hM hv ⟨z, hzK⟩ L x
  have hvt : 1 / 4 ≤ v t := ht.2
  have htlow := chord_le_cost hL' x t hvt (hu t ht.1)
  have hlow : c * d ≤ distance M v L x := by
    rw [htD]
    exact (hfar t ht.1 (by linarith)).trans htlow
  have hupper : distance M v L x ≤ C * Real.exp (3 * L / 4) * d := by
    have hwz : L * (1 - v z ^ 2) ≤ 3 * L / 4 := by
      have hw : 1 - v z ^ 2 ≤ 3 / 4 := by nlinarith only [hzv]
      linarith only [mul_le_mul_of_nonneg_left hw hL']
    rw [htD]
    refine (htmin z hzK).trans ?_
    unfold cost
    exact (mul_le_mul hzd (Real.exp_le_exp.mpr hwz) (Real.exp_pos _).le
      (mul_pos hC hd).le).trans_eq (by ring)
  refine ⟨⟨t, ht, htD⟩, hlow, hupper, ?_⟩
  intro y hy heq
  have hyv : 1 / 4 ≤ v y := hy.2
  have hylen := (chord_le_cost hL' x y hyv (hu y hy.1)).trans (heq.symm.trans_le hupper)
  refine ⟨?_, hylen, ?_⟩
  · by_contra! hfail
    have hyq := le_antisymm hfail hyv
    have hf := hfar y hy.1 (by linarith)
    have hlt := mul_lt_mul_of_pos_right (exclude_rim hc hC hL) hd
    have hcontr : C * Real.exp (3 * L / 4) * d < distance M v L x := by
      rw [heq]
      unfold cost
      rw [hyq]
      refine hlt.trans_le ?_
      rw [mul_right_comm c]
      exact mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le
    exact (not_lt_of_ge hupper) hcontr
  · intro δ hδ
    refine hylen.trans_lt ?_
    rw [mul_comm]
    exact (lt_div_iff₀ (mul_pos hC (Real.exp_pos _))).mp hδ


/-- Uniform negative coefficient in the two contact-angle branches. -/
def contactEpsilon (n : ℝ) : ℝ := 1/(16*n)

def contactCoercivity (n L : ℝ) : ℝ :=
  min ((contactEpsilon n)^2/(2*L)) (1/(2*n))

def contactNumerator (n L ell ζ p q : ℝ) : ℝ :=
  n*(1+ell^2)-2*ell*(n-1+ζ)-2*p^2-2*ell^2*q^2-ell^2*q^2/(2*L)

theorem contactCoercivity_pos {n L : ℝ} (hn : 1 ≤ n) (hL : 0 < L) :
    0 < contactCoercivity n L := by
  unfold contactCoercivity contactEpsilon
  exact lt_min (by positivity) (by positivity)

/-- The two scalar branches of the contact inequality, with the geometric
parameters normalized by the tangential chord length γ. The conclusion
uses actual p² and has a dimension- and weight-dependent positive
coefficient. -/
theorem contact_numerator_coercive {n L r γ a b ζ t : ℝ}
    (hn : 1 ≤ n) (hL : 0 < L) (hγ : 0 < γ)
    (hγr : γ^2 = 1-r^2/4)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (ht : 0 ≤ t) (ht' : t^2 = 1-a^2)
    (hz : 1-ζ ≤ a^2+b^2) (hz' : t-b^2-a*b ≤ ζ) :
    ∃ ell ∈ Icc (0:ℝ) 1,
      contactNumerator n L ell ζ (γ*a) (γ*b) ≤
        r^2 - contactCoercivity n L * (γ*a)^2 := by
  let ε := contactEpsilon n
  let c := contactCoercivity n L
  have hn0 : 0 < n := by linarith
  have hε : 0 < ε := by dsimp [ε,contactEpsilon]; positivity
  have hεn : ε*n = 1/16 := by dsimp [ε,contactEpsilon]; field_simp <;> ring
  have hε1 : ε ≤ 1/16 := by
    nlinarith only [hεn, mul_nonneg hε.le (sub_nonneg.mpr hn)]
  have hc1 : c ≤ ε^2/(2*L) := min_le_left _ _
  have hc2 : c ≤ 1/(2*n) := min_le_right _ _
  have ha2 : a^2 ≤ 1 := by nlinarith only [mul_nonneg ha (sub_nonneg.mpr ha'),ha']
  have hb2 : b^2 ≤ 1 := by nlinarith only [mul_nonneg hb (sub_nonneg.mpr hb'),hb']
  have hγ2 : γ^2 ≤ 1 := by nlinarith only [hγr,sq_nonneg r]
  have ht1 : t ≤ 1 := by nlinarith only [sq_nonneg a,ht',sq_nonneg (t-1)]
  by_cases h : ε*a ≤ b
  · refine ⟨1,⟨zero_le_one,le_refl _⟩,?_⟩
    have hq : ε*(γ*a) ≤ γ*b := by nlinarith only [mul_le_mul_of_nonneg_left h hγ.le]
    have hq2 : ε^2*(γ*a)^2 ≤ (γ*b)^2 := by
      have H := mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ γ*b+ε*(γ*a) by positivity)
      nlinarith only [H]
    have hneg : c*(γ*a)^2 ≤ (γ*b)^2/(2*L) := by
      calc
        c*(γ*a)^2 ≤ (ε^2/(2*L))*(γ*a)^2 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg _)
        _ = (ε^2*(γ*a)^2)/(2*L) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hq2 (by positivity)
    have hgeom : 2*(1-ζ)-2*(γ*a)^2-2*(γ*b)^2 ≤ r^2 := by
      have h1 := mul_le_mul_of_nonneg_left (add_le_add ha2 hb2) (sq_nonneg r)
      have h2 := congrArg (fun x : ℝ => x*(a^2+b^2)) hγr
      nlinarith only [hz,h1,h2]
    unfold contactNumerator
    dsimp only [c] at hneg
    norm_num
    linarith only [hgeom,hneg]
  · let ell := (n-1+t)/n
    have hell : 0 ≤ ell := div_nonneg (by linarith) hn0.le
    have hell1 : ell ≤ 1 := (div_le_iff₀ hn0).mpr (by linarith)
    have helln : n*ell = n-1+t := by dsimp [ell]; field_simp <;> ring
    have hb'' : b ≤ ε*a := (lt_of_not_ge h).le
    have hbb : b^2+a*b ≤ (ε+ε^2)*a^2 := by
      have h1 := mul_nonneg (sub_nonneg.mpr hb'') (show 0 ≤ ε*a+b by positivity)
      have h2 := mul_le_mul_of_nonneg_left hb'' ha
      nlinarith only [h1,h2]
    have hεsmall : 2*(ε+ε^2) ≤ 1/(2*n) := by
      have hs := mul_nonneg hε.le (sub_nonneg.mpr hε1)
      have hs' := mul_le_mul_of_nonneg_left (show ε*(1/16) - ε^2 ≥ 0 by nlinarith only [hs]) hn0.le
      apply (le_div_iff₀ (show 0<2*n by positivity)).mpr
      nlinarith only [hs',hεn,congrArg (fun x:ℝ => x*(1/16)) hεn]
    have hcAngle : 2*ell*(t-ζ) ≤ a^2/(2*n) := by
      have hz'' : t-ζ ≤ (ε+ε^2)*a^2 := by linarith only [hz',hbb]
      calc
        2*ell*(t-ζ) ≤ 2*ell*((ε+ε^2)*a^2) :=
          mul_le_mul_of_nonneg_left hz'' (by positivity)
        _ ≤ 2*((ε+ε^2)*a^2) := by
          have hh := mul_le_mul_of_nonneg_right hell1 (show 0 ≤ (ε+ε^2)*a^2 by positivity)
          linarith only [hh]
        _ = (2*(ε+ε^2))*a^2 := by ring
        _ ≤ (1/(2*n))*a^2 := mul_le_mul_of_nonneg_right hεsmall (sq_nonneg _)
        _ = _ := by ring
    have hbase : n*(1+ell^2)-2*ell*(n-1+t)-2*a^2 ≤ -a^2/n := by
      apply (mul_le_mul_iff_left₀ hn0).mp
      have h1 := congrArg (fun x : ℝ => x*ell*n) helln
      have h2 := congrArg (fun x : ℝ => x*(n-1+t)) helln
      have h3 := congrArg (fun x : ℝ => x*n) ht'
      have h4 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hn) ht) (sub_nonneg.mpr ht1)
      rw [div_mul_cancel₀ _ hn0.ne']
      nlinarith only [helln,h1,h2,ht',h3,h4]
    have hrad : -2*(γ*a)^2 ≤ -2*a^2+r^2/2 := by
      have h1 := mul_le_mul_of_nonneg_left ha2 (sq_nonneg r)
      have h2 := congrArg (fun x : ℝ => x*a^2) hγr
      nlinarith only [h1,h2]
    have hcq : c*(γ*a)^2 ≤ a^2/(2*n) := by
      calc
        c*(γ*a)^2 ≤ (1/(2*n))*(γ*a)^2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
        _ ≤ (1/(2*n))*a^2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) hγ2
        _ = _ := by ring
    have hqNeg : 0 ≤ 2*ell^2*(γ*b)^2 := by positivity
    have hqNeg' : 0 ≤ ell^2*(γ*b)^2/(2*L) := by positivity
    have hR : 0 ≤ r^2 := sq_nonneg _
    refine ⟨ell,⟨hell,hell1⟩,?_⟩
    unfold contactNumerator
    dsimp only [c] at hcq
    have hdiv : -a^2/n = -2*(a^2/(2*n)) := by ring
    rw [hdiv] at hbase
    nlinarith only [hbase,hcAngle,hrad,hcq,hqNeg,hqNeg',hR]

end Contacts
end YauGap
