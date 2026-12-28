module

public import YauGap.Normal.LogPath
public import YauGap.Spectral.NormalChainResolvent

/-! # Integrated intrinsic defect of the two normal filters -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Function
open scoped Topology

namespace YauGap.Normal

open Spectral

variable {n : ℕ} {M : Set (E (n+2))} (hM : Hypersurface M) (hn : 0 < n)

def mixed (x : testSpace hM) (t : ℝ) := logR hM hn t (logP hM hn t x)

theorem continuous_mixed (x : testSpace hM) : Continuous (mixed hM hn x) :=
  continuous_logR_path hM hn (continuous_logP hM hn x)

theorem mixed_budget (x : testSpace hM) :
    Integrable (fun t => B hM (mixed hM hn x t) (mixed hM hn x t)) ∧
    (∫ t, B hM (mixed hM hn x t) (mixed hM hn x t)) ≤ B hM x x / 2 := by
  let F := fun t => B hM (logP hM hn t x) (logP hM hn t x)
  let F' := fun t => 2 * B hM (logP hM hn t x) (mixed hM hn x t)
  have hp := continuous_logP hM hn x
  have hm := continuous_mixed hM hn x
  refine integrable_log_defect_bound F F' _ _ ?_ ?_ ?_ (fun _ => B_nonneg hM hn _)
    (fun _ => B_nonneg hM hn _) (fun t => (B_contract hM hn (Real.exp_pos (-t)) x).1) ?_
  · exact fun t => hasDerivAt_quadratic_path (B hM) (B_symm hM) (hasDerivAt_logP hM hn x t)
  · exact continuous_const.mul (((B hM).continuous.comp hp).clm_apply hm)
  · exact ((B hM).continuous.comp hm).clm_apply hm
  · exact fun t => resolvent_log_derivative_lower_bound (B hM).toBilinForm
      (logP hM hn t) (logR hM hn t) (P_add_R hM hn _) (B_cross hM hn (Real.exp_pos (-t))) x

def logChain (p : ℕ) (j : ℤ) (x : testSpace hM) (t : ℝ) :=
  normalChainBalanced (logP hM hn t) (logR hM hn t) p
    ((p : ℤ) - j).toNat ((p : ℤ) + j).toNat x

theorem embed_logChain (p : ℕ) (j : ℤ) (x : testSpace hM) (t : ℝ) :
    embed hM (logChain hM hn p j x t) =
      normalChainResolventFilter (inverseNormal hM) (Real.exp (-t)) p j (embed hM x) := by
  have hP : Semiconj (embed hM) (logP hM hn t)
      ((inverseNormal hM).P (Real.exp (-t))) := embed_P hM hn (Real.exp_pos _)
  have hR : Semiconj (embed hM) (logR hM hn t)
      ((inverseNormal hM).R (Real.exp (-t))) := embed_R hM hn (Real.exp_pos _)
  unfold logChain normalChainResolventFilter normalChainBalanced
  rw [map_smul, hP.iterate_right, hR.iterate_right]
  rfl

theorem continuous_logP_path {f : ℝ → testSpace hM} (hf : Continuous f) :
    Continuous (fun t => logP hM hn t (f t)) := by
  apply (hf.sub (continuous_logR_path hM hn hf)).congr
  intro t
  exact sub_eq_of_eq_add (P_add_R hM hn _ (f t)).symm

theorem continuous_logChain (p : ℕ) (j : ℤ) (x : testSpace hM) :
    Continuous (logChain hM hn p j x) := by
  have hR (b : ℕ) : Continuous (fun t => (logR hM hn t)^[b] x) := by
    induction b with
    | zero => exact continuous_const
    | succ b ih =>
      simp only [iterate_succ_apply']
      exact continuous_logR_path hM hn ih
  have hP (a b : ℕ) : Continuous (fun t => (logP hM hn t)^[a] ((logR hM hn t)^[b] x)) := by
    induction a with
    | zero => exact hR b
    | succ a ih =>
      simp only [iterate_succ_apply']
      exact continuous_logP_path hM hn ih
  exact (continuous_const (y := (4 : ℝ)^p)).smul (hP ((p : ℤ) - j).toNat ((p : ℤ) + j).toNat)

def energy (p : ℕ) (j : ℤ) (x : testSpace hM) (t : ℝ) :=
  B hM (logChain hM hn p j x t) (logChain hM hn p j x t)

theorem energy_upper {p : ℕ} (hp : 2 ≤ p) {j : ℤ} (hj : j = 0 ∨ j = 1)
    (x : testSpace hM) (t : ℝ) :
    energy hM hn p j x t ≤ 16 ^ p * B hM (mixed hM hn x t) (mixed hM hn x t) := by
  have hc := normal_filters_defect_bound (B hM).toBilinForm (B_symm hM) (B_nonneg hM hn)
    (logP hM hn t) (logR hM hn t) (P_add_R hM hn _) (B_cross hM hn (Real.exp_pos (-t))) p hp x
  have he := resolvent_commute (logP hM hn t) (logR hM hn t) (P_add_R hM hn _) x
  rw [he] at hc
  rcases hj with rfl | rfl
  · simp only [energy,logChain,sub_zero,add_zero,Int.toNat_natCast]
    exact hc.1
  · have h₁ : ((p : ℤ) - 1).toNat = p-1 := by omega
    have h₂ : ((p : ℤ) + 1).toNat = p+1 := by omega
    simp only [energy,logChain,h₁,h₂]
    exact hc.2

theorem energy_budget {p : ℕ} (hp : 2 ≤ p) {j : ℤ} (hj : j = 0 ∨ j = 1)
    (x : testSpace hM) :
    Integrable (energy hM hn p j x) ∧
      (∫ t, energy hM hn p j x t) ≤ 16 ^ p * B hM x x / 2 := by
  have hg := continuous_logChain hM hn p j x
  have he : Continuous (energy hM hn p j x) := ((B hM).continuous.comp hg).clm_apply hg
  have hpos (t) : 0 ≤ energy hM hn p j x t := B_nonneg hM hn _
  obtain ⟨hi,hb⟩ := mixed_budget hM hn x
  have hu := energy_upper hM hn hp hj x
  have hi' := hi.const_mul ((16 : ℝ) ^ p)
  have hE := hi'.mono_nonneg he.aestronglyMeasurable
    (Eventually.of_forall hpos) (Eventually.of_forall hu)
  refine ⟨hE,(integral_mono hE hi' hu).trans ?_⟩
  rw [integral_const_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end YauGap.Normal
