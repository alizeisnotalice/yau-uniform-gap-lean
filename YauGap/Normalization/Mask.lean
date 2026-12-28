module

public import YauGap.Normalization.Dyadic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Int.Interval

/-! # Smooth logarithmic masks and uniform square-list bounds -/

@[expose] public noncomputable section

open scoped BigOperators ContDiff Topology
open Filter Function Set Metric

namespace YauGap.Normalization

def amplitudeBump : ContDiffBump (0 : ℝ) :=
  ⟨1,2,by norm_num,by norm_num⟩

/-- Mask as a function of the base-two logarithm of the absolute value. -/
def logProfile (L : ℕ) (j : ℤ) (x : ℝ) : ℝ :=
  amplitudeBump ((x-j)/L)

def logarithmicMask (L : ℕ) (j : ℤ) (u : ℝ) : ℝ :=
  if u = 0 then 0 else logProfile L j (Real.log u / Real.log 2)

theorem logProfile_smooth (L : ℕ) (j : ℤ) : ContDiff ℝ ∞ (logProfile L j) :=
  amplitudeBump.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem logProfile_range (L : ℕ) (j : ℤ) (x : ℝ) : logProfile L j x ∈ Icc 0 1 :=
  ⟨amplitudeBump.nonneg, amplitudeBump.le_one⟩

theorem logarithmicMask_range (L : ℕ) (j : ℤ) (x : ℝ) : logarithmicMask L j x ∈ Icc 0 1 := by
  by_cases hx : x = 0
  · simp [logarithmicMask, hx]
  · rw [logarithmicMask, if_neg hx]
    exact logProfile_range _ _ _

theorem logProfile_zero_of_le {L : ℕ} (hL : 0 < L) {j : ℤ} {x : ℝ}
    (hx : 2*(L:ℝ) ≤ |x-j|) : logProfile L j x = 0 := by
  unfold logProfile
  by_contra h
  have hs : (x-j)/(L:ℝ) ∈ Function.support (amplitudeBump : ℝ → ℝ) := h
  rw [amplitudeBump.support_eq, mem_ball, Real.dist_eq, sub_zero, abs_div,
    (show |(L:ℝ)| = L from abs_of_nonneg (by positivity))] at hs
  exact (not_lt_of_ge ((le_div_iff₀ (Nat.cast_pos.mpr hL)).mpr hx)) hs

/-- For each fixed width and level, the mask vanishes on a neighborhood of zero. -/
theorem logarithmicMask_eventually_zero {L : ℕ} (hL : 0 < L) (j : ℤ) :
    logarithmicMask L j =ᶠ[𝓝 0] (fun _ => 0) := by
  let R := Real.exp ((j - 2*(L:ℝ)) * Real.log 2)
  filter_upwards [ball_mem_nhds (0:ℝ) (Real.exp_pos _)] with y hy
  by_cases h : y = 0
  · simp [logarithmicMask, h]
  · rw [logarithmicMask, if_neg h]
    have hyR : |y| < R := by simpa [R, mem_ball, Real.dist_eq] using hy
    have hlo := Real.log_lt_log (abs_pos.mpr h) hyR
    rw [Real.log_abs, show Real.log R = (j - 2*(L:ℝ))*Real.log 2 from Real.log_exp _] at hlo
    have hlog : Real.log y / Real.log 2 < (j:ℝ)-2*(L:ℝ) :=
      (div_lt_iff₀ (Real.log_pos (by norm_num))).mpr hlo
    exact logProfile_zero_of_le hL ((show 2*(L:ℝ) ≤ -(Real.log y/Real.log 2-(j:ℝ)) by linarith).trans
      (neg_le_abs _))

theorem logarithmicMask_smooth {L : ℕ} (hL : 0 < L) (j : ℤ) :
    ContDiff ℝ ∞ (logarithmicMask L j) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    exact logarithmicMask_eventually_zero hL j
  · apply ((logProfile_smooth L j).contDiffAt.comp x
      ((Real.contDiffAt_log.mpr hx).div_const (Real.log 2))).congr_of_eventuallyEq
    filter_upwards [isOpen_compl_singleton.eventually_mem (show x ∉ ({0}:Set ℝ) by simpa using hx)] with y hy
    simp [logarithmicMask, show y ≠ 0 by simpa using hy]

theorem logarithmicMask_one_on_band {X : Type*} {u : X → ℝ} {L : ℕ} (hL : 0 < L)
    {j : ℤ} {x : X} (hx : x ∈ amplitudeBand u j) :
    logarithmicMask L j (u x) = 1 := by
  have ht := (amplitude_pos j).trans_le hx.1
  rw [logarithmicMask, if_neg (abs_pos.mp ht), logProfile]
  have hlog := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hlo := Real.log_le_log (amplitude_pos j) hx.1
  have hhi := Real.log_lt_log ht hx.2
  change Real.log ((2:ℝ)^j) ≤ Real.log |u x| at hlo
  rw [Real.log_zpow, Real.log_abs] at hlo
  rw [← amplitude_succ] at hhi
  change Real.log |u x| < Real.log ((2:ℝ)^(j+1)) at hhi
  rw [Real.log_abs, Real.log_zpow, Int.cast_add, Int.cast_one] at hhi
  have hl : (j:ℝ) ≤ Real.log (u x) / Real.log 2 := (le_div_iff₀ hlog).mpr hlo
  have hh : Real.log (u x) / Real.log 2 < (j:ℝ)+1 := (div_lt_iff₀ hlog).mpr hhi
  apply amplitudeBump.one_of_mem_closedBall
  rw [mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (sub_nonneg.mpr hl),
    abs_of_nonneg (Nat.cast_nonneg L)]
  change _ ≤ (1:ℝ)
  exact (div_le_iff₀ (Nat.cast_pos.mpr hL)).mpr (by
    rw [one_mul]
    have h1 : (1:ℝ) ≤ L := by exact_mod_cast hL
    linarith)

theorem exists_amplitudeBump_deriv_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, |deriv amplitudeBump x| ≤ D := by
  have hC : Continuous (deriv amplitudeBump) := (amplitudeBump.contDiff (n := 1)).continuous_deriv
    (by norm_num)
  obtain ⟨D,hD⟩ := ((amplitudeBump.hasCompactSupport.deriv).image (hC.abs)).bddAbove
  refine ⟨max D 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport (deriv amplitudeBump)
  · exact (hD ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    exact le_max_right _ _

theorem deriv_logProfile (L : ℕ) (j : ℤ) (x : ℝ) :
    deriv (logProfile L j) x = deriv amplitudeBump ((x-j)/L) / L := by
  have ha := (amplitudeBump.contDiff (n := ⊤)).differentiable (by simp)
  have hg := ((hasDerivAt_id x).sub_const (j:ℝ)).div_const (L:ℝ)
  have h := (ha ((x-j)/L)).hasDerivAt.comp x hg
  change deriv (fun y : ℝ => amplitudeBump ((y-j)/L)) x = _
  simpa only [Function.comp_def, id_eq, one_div, one_mul, div_eq_mul_inv] using h.deriv

theorem logProfile_deriv_zero_off {L : ℕ} (hL : 0 < L) {j : ℤ} {x : ℝ}
    (hx : 2*(L:ℝ) < |x-j|) : deriv (logProfile L j) x = 0 := by
  rw [deriv_logProfile]
  suffices ((x-j)/(L:ℝ)) ∉ tsupport (amplitudeBump : ℝ → ℝ) by
    rw [deriv_of_notMem_tsupport this, zero_div]
  rw [amplitudeBump.tsupport_eq, mem_closedBall, Real.dist_eq, sub_zero, abs_div,
    abs_of_nonneg (show 0 ≤ (L:ℝ) by positivity)]
  exact not_le_of_gt ((lt_div_iff₀ (Nat.cast_pos.mpr hL)).mpr hx)

def activeIndices (L : ℕ) (x : ℝ) : Finset ℤ :=
  Finset.Icc (⌊x⌋ - 2*(L:ℤ)) (⌊x⌋ + 2*(L:ℤ) + 1)

theorem mem_activeIndices_of_near {L : ℕ} {x : ℝ} {j : ℤ} (hj : |x-j| ≤ 2*(L:ℝ)) :
    j ∈ activeIndices L x := by
  rw [activeIndices, Finset.mem_Icc]
  have hfloor := Int.floor_le x
  have hsucc := Int.lt_floor_add_one x
  have hplus := (abs_le.mp hj).2
  have hminus := (abs_le.mp hj).1
  constructor
  · exact_mod_cast (show (⌊x⌋:ℝ)-2*(L:ℝ) ≤ j by linarith)
  · exact_mod_cast (show (j:ℝ) ≤ (⌊x⌋:ℝ)+2*(L:ℝ)+1 by linarith)

theorem activeIndices_card (L : ℕ) (x : ℝ) :
    (activeIndices L x).card = 4*L+2 := by
  rw [activeIndices, Int.card_Icc]
  omega

/-- Squared mask values and squared log-translated derivatives have uniform
finite-list bounds, independent of truncation. -/
theorem logProfile_square_bounds {L : ℕ} (hL : 0 < L) (F : Finset ℤ) (x : ℝ)
    {D : ℝ} (hD : 0 ≤ D) (hχ : ∀ y, |deriv amplitudeBump y| ≤ D) :
    (∑ j ∈ F, (logProfile L j x)^2) ≤ 6*(L:ℝ) ∧
      (∑ j ∈ F, (deriv (logProfile L j) x)^2) ≤ 6*D^2/(L:ℝ) := by
  let S := F ∩ activeIndices L x
  have hS : (S.card:ℝ) ≤ 6*(L:ℝ) := by
    have h := Finset.card_le_card (Finset.inter_subset_right : S ⊆ activeIndices L x)
    change S.card ≤ (activeIndices L x).card at h
    rw [activeIndices_card] at h
    exact_mod_cast (show S.card ≤ 6*L by omega)
  have hz (j : ℤ) (hj : j ∈ F) (hjs : j ∉ S) : 2*(L:ℝ) < |x-j| := by
    apply lt_of_not_ge
    intro hh
    exact hjs (Finset.mem_inter.mpr ⟨hj,mem_activeIndices_of_near hh⟩)
  have hsub : S ⊆ F := Finset.inter_subset_left
  constructor
  · rw [← Finset.sum_subset hsub (fun j hj hjs => by rw [logProfile_zero_of_le hL (hz j hj hjs).le]; simp)]
    exact (Finset.sum_le_sum (g := fun _ => (1:ℝ)) (fun j _ =>
      pow_le_one₀ (logProfile_range L j x).1 (logProfile_range L j x).2)).trans
      (by simpa using hS)
  · rw [← Finset.sum_subset hsub (fun j hj hjs => by rw [logProfile_deriv_zero_off hL (hz j hj hjs)]; simp)]
    have hPos : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
    have hg (j : ℤ) : (deriv (logProfile L j) x)^2 ≤ (D/(L:ℝ))^2 := by
      rw [deriv_logProfile, ← sq_abs (deriv amplitudeBump _ / (L:ℝ)), abs_div, abs_of_pos hPos]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hχ _) hPos.le) 2
    calc
      ∑ j ∈ S, (deriv (logProfile L j) x)^2 ≤ ∑ _j ∈ S, (D/(L:ℝ))^2 :=
        Finset.sum_le_sum (fun j _ => hg j)
      _ = (S.card:ℝ)*(D/(L:ℝ))^2 := by simp [nsmul_eq_mul]
      _ ≤ (6*(L:ℝ))*(D/(L:ℝ))^2 := mul_le_mul_of_nonneg_right hS (sq_nonneg _)
      _ = 6*D^2/(L:ℝ) := by field_simp

end YauGap.Normalization
