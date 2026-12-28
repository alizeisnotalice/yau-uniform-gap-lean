module

public import YauGap.Rotation.ScalarKernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Topology.Piecewise
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory Set Real Filter
open scoped Topology

namespace YauGap.Rotation

noncomputable section

/-- The mass above radius `l` for a radial probability density on the spherical
volume element with area factor `ω`. -/
def radialRotationTail (n : ℕ) (ω t : ℝ) (k : ℝ → ℝ) (l : ℝ) : ℝ :=
  ∫ a in l..t, k a * (ω * Real.sin a ^ n)

theorem edgeWeight_antitone (n : ℕ) : Antitone (edgeWeight n) := by
  intro a b hab
  exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right _ (sub_le_sub_left hab _))
    (by positivity)

theorem edgeWeight_nonneg (n : ℕ) (a : ℝ) : 0 ≤ edgeWeight n a :=
  Real.rpow_nonneg (le_max_right _ _) _

theorem edgeWeight_le_one (n : ℕ) {a : ℝ} (ha : 0 ≤ a) : edgeWeight n a ≤ 1 := by
  calc
    edgeWeight n a ≤ edgeWeight n 0 := edgeWeight_antitone n ha
    _ = 1 := by simp [edgeWeight]

/-- Integrating the scalar kernel against the spherical radial volume element
keeps the entire outer-edge weight, with one additional factor `1 - l/t`. -/
theorem radialRotationTail_nonneg_le (n : ℕ) {ω t C l : ℝ} {k : ℝ → ℝ}
    (hω : 0 ≤ ω) (hC : 0 ≤ C) (ht : 0 < t) (htπ : t ≤ π / 2) (hl : 0 ≤ l)
    (hlt : l ≤ t) (hkint : IntervalIntegrable (fun a ↦ k a * (ω * Real.sin a ^ n)) volume l t)
    (hk : ∀ a ∈ Icc l t, 0 ≤ k a ∧ k a ≤ C / t ^ (n + 1) * edgeWeight n (a / t)) :
    0 ≤ radialRotationTail n ω t k l ∧
      radialRotationTail n ω t k l ≤ ω * C * edgeWeight n (l / t) * (1 - l / t) := by
  have hs (a : ℝ) (ha : a ∈ Icc l t) : 0 ≤ Real.sin a ∧ Real.sin a ≤ t := by
    have ha₀ := hl.trans ha.1
    exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi ha₀
      (ha.2.trans (htπ.trans (by linarith [Real.pi_pos]))), (Real.sin_le ha₀).trans ha.2⟩
  constructor
  · exact intervalIntegral.integral_nonneg hlt (fun a ha ↦ mul_nonneg (hk a ha).1
      (mul_nonneg hω (pow_nonneg (hs a ha).1 _)))
  · calc
      _ ≤ ∫ _ in l..t, ω * C * edgeWeight n (l / t) / t := by
        refine intervalIntegral.integral_mono_on hlt hkint
          (intervalIntegrable_const) (fun a ha ↦ ?_)
        have he := edgeWeight_antitone n (div_le_div_of_nonneg_right ha.1 ht.le)
        have hpower := pow_le_pow_left₀ (hs a ha).1 (hs a ha).2 n
        calc
          k a * (ω * Real.sin a ^ n)
            ≤ (C / t ^ (n + 1) * edgeWeight n (a / t)) * (ω * Real.sin a ^ n) :=
              mul_le_mul_of_nonneg_right (hk a ha).2 (mul_nonneg hω (pow_nonneg (hs a ha).1 _))
          _ ≤ (C / t ^ (n + 1) * edgeWeight n (l / t)) * (ω * t ^ n) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity))
              (mul_le_mul_of_nonneg_left hpower hω) (mul_nonneg hω (pow_nonneg (hs a ha).1 _))
              (mul_nonneg (by positivity) (edgeWeight_nonneg n (l / t)))
          _ = ω * C * edgeWeight n (l / t) / t := by
            rw [pow_succ]
            field_simp [ht.ne']
      _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        field_simp [ht.ne']

/-- Positive sign convention for the derivative of the compact radial Green
difference. The area factor is divided out of the flux. -/
def radialRotationFlux (n : ℕ) (ω t : ℝ) (k : ℝ → ℝ) (l : ℝ) : ℝ :=
  radialRotationTail n ω t k l / (ω * Real.sin l ^ n)

/-- Flux estimate using the radial Jacobian and the full edge weight. -/
theorem radialRotationFlux_nonneg_le (n : ℕ) {ω t C l : ℝ} {k : ℝ → ℝ}
    (hω : 0 < ω) (hC : 0 ≤ C) (ht : 0 < t) (htπ : t ≤ π / 2) (hl : 0 < l)
    (hlt : l ≤ t) (hkint : IntervalIntegrable (fun a ↦ k a * (ω * Real.sin a ^ n)) volume l t)
    (hk : ∀ a ∈ Icc l t, 0 ≤ k a ∧ k a ≤ C / t ^ (n + 1) * edgeWeight n (a / t)) :
    0 ≤ radialRotationFlux n ω t k l ∧ radialRotationFlux n ω t k l ≤
      C * (π / 2) ^ n * edgeWeight n (l / t) / l ^ n := by
  have hsin := Real.mul_le_sin hl.le (hlt.trans htπ)
  have hbase : 0 < 2 / π * l := by positivity
  have hden : 0 < ω * (2 / π * l) ^ n := mul_pos hω (pow_pos hbase _)
  have hsc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase.le hsin n) hω.le
  obtain ⟨hTail₀, hTail⟩ := radialRotationTail_nonneg_le n hω.le hC ht htπ hl.le hlt hkint hk
  constructor
  · exact div_nonneg hTail₀ (hden.le.trans hsc)
  · unfold radialRotationFlux
    calc
      _ ≤ radialRotationTail n ω t k l / (ω * (2 / π * l) ^ n) :=
        div_le_div_of_nonneg_left hTail₀ hden hsc
      _ ≤ ω * C * edgeWeight n (l / t) * (1 - l / t) / (ω * (2 / π * l) ^ n) :=
        div_le_div_of_nonneg_right hTail hden.le
      _ ≤ ω * C * edgeWeight n (l / t) / (ω * (2 / π * l) ^ n) := by
        apply div_le_div_of_nonneg_right _ hden.le
        exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg hω.le hC) (edgeWeight_nonneg n _))
          (sub_le_self _ (div_nonneg hl.le ht.le))
      _ = _ := by
        rw [mul_pow, div_pow]
        field_simp [hω.ne', Real.pi_ne_zero, hl.ne']
        rw [mul_assoc (C * edgeWeight n (l / t)), ← mul_pow, show 2 * (π / 2) = π by ring]

/-- Radial compact kernel with the sign giving positive Green singularity. -/
def radialCompactGreen (n : ℕ) (ω t : ℝ) (k : ℝ → ℝ) (l : ℝ) : ℝ :=
  if 0 < l ∧ l < t then ∫ a in l..t, radialRotationFlux n ω t k a else 0

theorem radialCompactGreen_outer (n : ℕ) (ω t : ℝ) (k : ℝ → ℝ) {l : ℝ}
    (hlt : t ≤ l) : radialCompactGreen n ω t k l = 0 := by
  simp [radialCompactGreen, not_lt_of_ge hlt]

private theorem radialRotationFlux_continuousOn (n : ℕ) {ω t : ℝ} {k : ℝ → ℝ}
    (hω : 0 < ω) (ht : 0 ≤ t) (htπ : t ≤ π / 2)
    (hkint : IntegrableOn (fun a ↦ k a * (ω * Real.sin a ^ n)) (Icc 0 t)) :
    ContinuousOn (radialRotationFlux n ω t k) (Ioc 0 t) := by
  have hTail : ContinuousOn (radialRotationTail n ω t k) (Icc 0 t) := by
    have hI : IntegrableOn (fun a ↦ k a * (ω * Real.sin a ^ n)) (uIcc 0 t) := by
      rwa [uIcc_of_le ht]
    unfold radialRotationTail
    rw [← uIcc_of_le ht]
    exact intervalIntegral.continuousOn_primitive_interval_left hI
  refine (hTail.mono Ioc_subset_Icc_self).div
    (continuous_const.mul (Real.continuous_sin.pow _)).continuousOn (fun a ha ↦ ?_)
  exact (mul_pos hω (pow_pos (Real.sin_pos_of_pos_of_lt_pi ha.1
    (ha.2.trans_lt (htπ.trans_lt (by linarith [Real.pi_pos])))) _)).ne'

/-- The radial Green kernel is an actual antiderivative of the flux at every
interior radius; the scalar density itself need only be integrable. -/
theorem radialCompactGreen_hasDerivAt (n : ℕ) {ω t l : ℝ} {k : ℝ → ℝ}
    (hω : 0 < ω) (htπ : t ≤ π / 2) (hl : 0 < l) (hlt : l < t)
    (hkint : IntegrableOn (fun a ↦ k a * (ω * Real.sin a ^ n)) (Icc 0 t)) :
    HasDerivAt (radialCompactGreen n ω t k) (-radialRotationFlux n ω t k l) l := by
  have hCont := radialRotationFlux_continuousOn n hω (hl.trans hlt).le htπ hkint
  have hInt : IntervalIntegrable (radialRotationFlux n ω t k) volume l t :=
    (hCont.mono (Icc_subset_Ioc_left hl)).intervalIntegrable_of_Icc hlt.le
  have hmeas := ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo
    (hCont.mono Ioo_subset_Ioc_self) l ⟨hl, hlt⟩
  have hd := intervalIntegral.integral_hasDerivAt_left hInt hmeas
    ((hCont l ⟨hl, hlt.le⟩).continuousAt (Ioc_mem_nhds hl hlt))
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hl hlt] with a ha
  simp [radialCompactGreen, ha.1, ha.2]

/-- Pointwise kernel size and derivative bounds in the original spherical
distance, with no regularity assumption on the scalar density beyond integrability. -/
theorem radialCompactGreen_size_and_deriv (n : ℕ) (hn : 2 ≤ n)
    {ω t C l : ℝ} {k : ℝ → ℝ}
    (hω : 0 < ω) (hC : 0 ≤ C) (htπ : t ≤ π / 2) (hl : 0 < l) (hlt : l < t)
    (hkint : IntegrableOn (fun a ↦ k a * (ω * Real.sin a ^ n)) (Icc 0 t))
    (hk : ∀ a ∈ Icc 0 t, 0 ≤ k a ∧ k a ≤ C / t ^ (n + 1) * edgeWeight n (a / t)) :
    0 ≤ radialCompactGreen n ω t k l ∧
      radialCompactGreen n ω t k l ≤
        (C * (π / 2) ^ n / ((n : ℝ) - 1)) * l ^ (1 - (n : ℝ)) ∧
      |deriv (radialCompactGreen n ω t k) l| ≤
        C * (π / 2) ^ n * edgeWeight n (l / t) / l ^ n := by
  have ht : 0 < t := hl.trans hlt
  have hcon := radialRotationFlux_continuousOn n hω ht.le htπ hkint
  have hFluxInt : IntervalIntegrable (radialRotationFlux n ω t k) volume l t :=
    (hcon.mono (Icc_subset_Ioc_left hl)).intervalIntegrable_of_Icc hlt.le
  have hFlux (a : ℝ) (ha : a ∈ Icc l t) := by
    have hInt : IntervalIntegrable (fun b ↦ k b * (ω * Real.sin b ^ n)) volume a t := by
      apply IntegrableOn.intervalIntegrable
      rw [uIcc_of_le ha.2]
      exact hkint.mono_set (Icc_subset_Icc (hl.le.trans ha.1) le_rfl)
    exact radialRotationFlux_nonneg_le n hω hC ht htπ (hl.trans_le ha.1) ha.2 hInt
      (fun b hb ↦ hk b ⟨(hl.le.trans ha.1).trans hb.1, hb.2⟩)
  refine ⟨?_, ?_, ?_⟩
  · rw [radialCompactGreen, ite_eq_left ⟨hl, hlt⟩]
    exact intervalIntegral.integral_nonneg hlt.le (fun a ha ↦ (hFlux a ha).1)
  · rw [radialCompactGreen, ite_eq_left ⟨hl, hlt⟩]
    have hD : 0 ≤ C * (π / 2) ^ n := by positivity
    have hne0 : (0 : ℝ) ∉ uIcc l t := by simp [uIcc_of_le hlt.le, hl.not_ge]
    have hn' : 1 < (n : ℝ) := by exact_mod_cast Nat.lt_of_succ_le hn
    have hpowInt := intervalIntegral.intervalIntegrable_rpow (μ := volume)
      (a := l) (b := t) (r := -(n : ℝ)) (.inr hne0)
    calc
      _ ≤ ∫ a in l..t, (C * (π / 2) ^ n) * a ^ (-(n : ℝ)) := by
        refine intervalIntegral.integral_mono_on hlt.le hFluxInt (hpowInt.const_mul _) (fun a ha ↦ ?_)
        rw [Real.rpow_neg (hl.le.trans ha.1), Real.rpow_natCast, ← div_eq_mul_inv]
        calc
          _ ≤ _ := (hFlux a ha).2
          _ ≤ _ := by
            apply div_le_div_of_nonneg_right _ (pow_nonneg (hl.le.trans ha.1) _)
            exact mul_le_of_le_one_right hD (edgeWeight_le_one n (div_nonneg (hl.le.trans ha.1) ht.le))
      _ = (C * (π / 2) ^ n / ((n : ℝ) - 1)) *
          (l ^ (1 - (n : ℝ)) - t ^ (1 - (n : ℝ))) := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (.inr ⟨by linarith, hne0⟩)]
        rw [show -(n : ℝ) + 1 = 1 - (n : ℝ) by ring]
        have h₁ : (1 - (n : ℝ)) ≠ 0 := by linarith
        have h₂ : ((n : ℝ) - 1) ≠ 0 := by linarith
        field_simp [h₁, h₂]
        ring
      _ ≤ _ := by
        gcongr
        exact sub_le_self _ (Real.rpow_nonneg ht.le _)
  · rw [(radialCompactGreen_hasDerivAt n hω htπ hl hlt hkint).deriv, abs_neg,
      abs_of_nonneg (hFlux l ⟨le_rfl, hlt.le⟩).1]
    exact (hFlux l ⟨le_rfl, hlt.le⟩).2

/-- The compact radial Green kernel has total volume mass of order `t²`,
including the spherical area factor. -/
theorem radialCompactGreen_mass_le (n : ℕ) (hn : 2 ≤ n)
    {ω t C : ℝ} {k : ℝ → ℝ} (hω : 0 < ω) (hC : 0 ≤ C) (ht : 0 < t)
    (htπ : t ≤ π / 2)
    (hkint : IntegrableOn (fun a ↦ k a * (ω * Real.sin a ^ n)) (Icc 0 t))
    (hk : ∀ a ∈ Icc 0 t, 0 ≤ k a ∧ k a ≤ C / t ^ (n + 1) * edgeWeight n (a / t)) :
    (∫⁻ l in Ioo 0 t, ENNReal.ofReal (radialCompactGreen n ω t k l * (ω * Real.sin l ^ n))) ≤
      ENNReal.ofReal ((ω * C * (π / 2) ^ n / ((n : ℝ) - 1)) * (t ^ 2 / 2)) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast Nat.lt_of_succ_le hn
  let D := ω * C * (π / 2) ^ n / ((n : ℝ) - 1)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hbound (l : ℝ) (hl : l ∈ Ioo 0 t) :
      radialCompactGreen n ω t k l * (ω * Real.sin l ^ n) ≤ D * l := by
    obtain ⟨hPos, hSize, _⟩ := radialCompactGreen_size_and_deriv n hn hω hC htπ
      hl.1 hl.2 hkint hk
    have hsin₀ := Real.sin_nonneg_of_nonneg_of_le_pi hl.1.le
      (hl.2.le.trans (htπ.trans (by linarith [Real.pi_pos])))
    have hSinPower := pow_le_pow_left₀ hsin₀ (Real.sin_le hl.1.le) n
    calc
      _ ≤ radialCompactGreen n ω t k l * (ω * l ^ n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSinPower hω.le) hPos
      _ ≤ (C * (π / 2) ^ n / ((n : ℝ) - 1) * l ^ (1 - (n : ℝ))) * (ω * l ^ n) :=
        mul_le_mul_of_nonneg_right hSize (mul_nonneg hω.le (pow_nonneg hl.1.le _))
      _ = D * l := by
        have hpow : l ^ (1 - (n : ℝ)) * l ^ n = l := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hl.1]
          simp
        unfold D
        calc
          _ = (ω * C * (π / 2) ^ n / ((n : ℝ) - 1)) *
              (l ^ (1 - (n : ℝ)) * l ^ n) := by ring
          _ = _ := by rw [hpow]
  have hInt : IntegrableOn (fun a : ℝ ↦ D * a) (Ioo 0 t) :=
    ((continuous_const.mul continuous_id').intervalIntegrable 0 t).1.mono_set Ioo_subset_Ioc_self
  have hPos : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] (fun a : ℝ ↦ D * a) :=
    ae_restrict_of_forall_mem measurableSet_Ioo (fun a ha ↦ mul_nonneg hD ha.1.le)
  calc
    _ ≤ ∫⁻ l in Ioo 0 t, ENNReal.ofReal (D * l) := lintegral_mono_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo (fun l hl ↦ ENNReal.ofReal_le_ofReal (hbound l hl)))
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hInt hPos, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_const_mul]
      rw [show (∫ x in (0 : ℝ)..t, x) = t ^ 2 / 2 by
        norm_num]

/-- At the sharp support edge the compact Green kernel has zero derivative.
The flux extends continuously across the edge by zero. -/
theorem radialCompactGreen_hasDerivAt_outerEdge (n : ℕ) {ω t : ℝ} {k : ℝ → ℝ}
    (hω : 0 < ω) (ht : 0 < t) (htπ : t ≤ π / 2)
    (hkint : IntegrableOn (fun a ↦ k a * (ω * Real.sin a ^ n)) (Icc 0 t)) :
    HasDerivAt (radialCompactGreen n ω t k) 0 t := by
  let Q : ℝ → ℝ := (Iic t).piecewise (radialRotationFlux n ω t k) (fun _ ↦ 0)
  have hqt : radialRotationFlux n ω t k t = 0 := by
    simp [radialRotationFlux, radialRotationTail]
  have hQ : ContinuousOn Q (Ioi 0) := by
    apply ContinuousOn.piecewise
    · intro a ha
      have he : a = t := mem_singleton_iff.mp (frontier_Iic_subset t ha.2)
      simp [he, hqt]
    · rw [isClosed_Iic.closure_eq]
      exact (radialRotationFlux_continuousOn n hω ht.le htπ hkint).mono
        (fun a ha ↦ ⟨ha.1, ha.2⟩)
    · exact continuousOn_const
  have hD := intervalIntegral.integral_hasDerivAt_left (by simp [IntervalIntegrable] : IntervalIntegrable Q volume t t)
    (ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioi hQ t ht)
    ((hQ t ht).continuousAt (Ioi_mem_nhds ht))
  have he : -Q t = 0 := by simp [Q, hqt]
  rw [he] at hD
  apply hD.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with l hl
  by_cases hlt : l < t
  · rw [radialCompactGreen, ite_eq_left ⟨hl, hlt⟩]
    symm
    apply intervalIntegral.integral_congr
    intro a ha
    rw [uIcc_of_le hlt.le] at ha
    exact piecewise_eq_of_mem (Iic t) _ _ ha.2
  · have htl := le_of_not_gt hlt
    rw [radialCompactGreen_outer n ω t k htl]
    symm
    have hEq : EqOn Q (fun _ ↦ 0) (uIcc l t) := by
      intro a ha
      rw [uIcc_of_ge htl] at ha
      rcases ha.1.eq_or_lt with he | he
      · simp [← he, Q, hqt]
      · exact piecewise_eq_of_notMem (Iic t) _ _ he.not_ge
    exact (intervalIntegral.integral_congr hEq).trans intervalIntegral.integral_zero

/-- Converting probability surface measure to geometric surface measure rescales
the compact Green kernel by the reciprocal of the surface area. -/
theorem radialCompactGreen_rescale (n : ℕ) {A ω t : ℝ}
    (hA : A ≠ 0) (k : ℝ → ℝ) (l : ℝ) :
    radialCompactGreen n (A * ω) t (fun a ↦ k a / A) l =
      radialCompactGreen n ω t k l / A := by
  have hTail (a : ℝ) :
      radialRotationTail n (A * ω) t (fun b ↦ k b / A) a = radialRotationTail n ω t k a := by
    unfold radialRotationTail
    apply intervalIntegral.integral_congr
    intro b _
    change k b / A * (A * ω * Real.sin b ^ n) = k b * (ω * Real.sin b ^ n)
    field_simp [hA]
  have hFlux (a : ℝ) :
      radialRotationFlux n (A * ω) t (fun b ↦ k b / A) a = radialRotationFlux n ω t k a / A := by
    unfold radialRotationFlux
    rw [hTail, div_div]
    congr 1
    ring
  by_cases hl : 0 < l ∧ l < t
  · simp only [radialCompactGreen, ite_eq_left hl, hFlux, intervalIntegral.integral_div]
  · simp [radialCompactGreen, hl]

end

end YauGap.Rotation
