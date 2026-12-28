module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace YauGap.Spectral

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [BorelSpace X] in
/-- Upper growth of positive order excludes all point masses. -/
theorem bessel_trace_no_atom (η : Measure X) (n : ℕ) (hn : 0 < n) (K : ℝ)
    (hGrowth : ∀ x r, 0 < r → r ≤ 1 → η (ball x r) ≤ ENNReal.ofReal (K * r^n)) (x : X) :
    η {x} = 0 := by
  have hR : Tendsto (fun j : ℕ => (1 / 2 : ℝ)^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have hP : Tendsto (fun j : ℕ => K * ((1 / 2 : ℝ)^j)^n) atTop (𝓝 0) := by
    simpa only [zero_pow (Nat.ne_of_gt hn), mul_zero] using tendsto_const_nhds.mul (hR.pow n)
  have hE : Tendsto (fun j : ℕ => ENNReal.ofReal (K * ((1 / 2 : ℝ)^j)^n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hP
  apply le_antisymm _ zero_le
  apply ge_of_tendsto hE
  exact Eventually.of_forall fun j => by
    have hPos : (0 : ℝ) < (1 / 2 : ℝ)^j := pow_pos (by norm_num) _
    have hLe : (1 / 2 : ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact (measure_mono (singleton_subset_iff.mpr (mem_ball_self hPos))).trans (hGrowth x _ hPos hLe)

omit [BorelSpace X] in
/-- Small-ball upper growth on a compact space controls its total mass
by a constant independent of the measure. -/
theorem bessel_trace_mass_bound_of_compact [CompactSpace X] :
    ∃ N : ℕ, ∀ (η : Measure X) (K : ℝ≥0∞), (∀ x, η (ball x 1) ≤ K) →
      η univ ≤ (N : ℝ≥0∞) * K := by
  classical
  have hCover : (univ : Set X) ⊆ ⋃ x : X, ball x 1 :=
    fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self zero_lt_one⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x : X => ball x 1)
    (fun _ => isOpen_ball) hCover
  refine ⟨T.card, fun η K hK => ?_⟩
  have hSub : (univ : Set X) ⊆ ⋃ x : T, ball (x : X) 1 := by
    rw [iUnion_subtype]
    exact hT
  calc
    _ ≤ ∑' x : T, η (ball (x : X) 1) := (measure_mono hSub).trans (measure_iUnion_le _)
    _ ≤ ∑' _ : T, K := tsum_le_tsum fun x => hK x.val
    _ = _ := by simp [tsum_fintype, nsmul_eq_mul]

/-- The actual dyadic shell estimate for a singular Bessel Gram kernel.
The exponent of the geometric ratio is `s - n`, hence for the Sobolev
trace exponent `s = n + 1 - 2β` it is exactly `1 - 2β`. -/
theorem bessel_trace_integral_dyadic (η : Measure X) (n : ℕ) (hn : 0 < n)
    (s K : ℝ) (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hGrowth : ∀ x r, 0 < r → r ≤ 1 → η (ball x r) ≤ ENNReal.ofReal (K * r^n))
    (x : X) (k : X → ℝ≥0∞) (T : ℝ≥0∞)
    (hNear : ∀ y, 0 < dist y x → dist y x < 1 → k y ≤ ENNReal.ofReal (dist y x ^ (-s)))
    (hFar : ∀ y, 1 ≤ dist y x → k y ≤ T) :
    (∫⁻ y, k y ∂η) ≤ ENNReal.ofReal (K * 2^s) * (1 - ENNReal.ofReal (2^(s - (n : ℝ))))⁻¹ +
      T * η univ := by
  let ρ (j : ℕ) : ℝ := (2 : ℝ) ^ (-(j : ℝ))
  let A (j : ℕ) : Set X := {y | ρ (j + 1) ≤ dist y x ∧ dist y x < ρ j}
  let q := ENNReal.ofReal ((2 : ℝ)^(s - (n : ℝ)))
  have hρp (j : ℕ) : 0 < ρ j := Real.rpow_pos_of_pos (by norm_num) _
  have hρ (j : ℕ) : ρ j = (1 / 2 : ℝ)^j := by
    dsimp only [ρ]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← inv_pow, one_div]
  have hρle (j : ℕ) : ρ j ≤ 1 := by
    rw [hρ]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hRt : Tendsto ρ atTop (𝓝 0) := by
    rw [funext hρ]
    exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have hDist : Measurable (fun y : X => dist y x) :=
    (continuous_id.dist continuous_const).measurable
  have hSh (j : ℕ) : MeasurableSet (A j) :=
    (measurableSet_le measurable_const hDist).inter (measurableSet_lt hDist measurable_const)
  have hInc (j : ℕ) : A j ⊆ ball x (ρ j) := fun _ hy => hy.2
  have hBound (j : ℕ) : (∫⁻ y in A j, k y ∂η) ≤ ENNReal.ofReal (K * 2^s) * q^j := by
    let C := ENNReal.ofReal (ρ (j + 1) ^ (-s))
    have hPt : ∀ᵐ y ∂η.restrict (A j), k y ≤ C := by
      filter_upwards [ae_restrict_mem (hSh j)] with y hy
      exact (hNear y ((hρp _).trans_le hy.1) (hy.2.trans_le (hρle j))).trans
        (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos (hρp _) hy.1 (neg_nonpos.mpr hs)))
    calc
      _ ≤ ∫⁻ _ in A j, C ∂η := lintegral_mono_ae hPt
      _ = C * η (A j) := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ C * ENNReal.ofReal (K * (ρ j)^n) := mul_le_mul_right
        ((measure_mono (hInc j)).trans (hGrowth x _ (hρp j) (hρle j))) _
      _ = _ := by
        change ENNReal.ofReal (ρ (j + 1) ^ (-s)) * ENNReal.ofReal (K * (ρ j)^n) =
          ENNReal.ofReal (K * 2^s) * ENNReal.ofReal ((2 : ℝ)^(s - (n : ℝ)))^j
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hρp _).le _),
          ← ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) j,
          ← ENNReal.ofReal_mul (mul_nonneg hK (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _))]
        congr 1
        have h₁ : ρ (j + 1) ^ (-s) = (2 : ℝ)^((j + 1 : ℝ)*s) := by
          dsimp only [ρ]
          rw [Nat.cast_add, Nat.cast_one, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1
          ring
        have h₂ : (ρ j)^n = (2 : ℝ)^(-(j : ℝ)*(n : ℝ)) := by
          dsimp only [ρ]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have h₃ : ((2 : ℝ)^(s - (n : ℝ)))^j = (2 : ℝ)^((s - (n : ℝ))*(j : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        rw [h₁, h₂, h₃]
        calc
          _ = K * ((2 : ℝ)^((j + 1 : ℝ)*s) * (2 : ℝ)^(-(j : ℝ)*(n : ℝ))) := by ring
          _ = K * ((2 : ℝ)^s * (2 : ℝ)^((s - (n : ℝ))*(j : ℝ))) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 2
            ring
          _ = _ := by ring
  have hCover : (univ : Set X) ⊆ ({x} ∪ (⋃ j, A j)) ∪ (ball x 1)ᶜ := by
    intro y _
    by_cases hy₁ : y ∈ ball x 1
    · left
      by_cases hy₀ : y = x
      · exact Or.inl (by simp [hy₀])
      · right
        have hd : 0 < dist y x := dist_pos.mpr hy₀
        have hEx : ∃ j : ℕ, ρ (j + 1) ≤ dist y x := by
          have hEv := (hRt.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hd)
          obtain ⟨j, hj⟩ := hEv.exists
          exact ⟨j, le_of_lt hj⟩
        let j := Nat.find hEx
        refine mem_iUnion.mpr ⟨j, Nat.find_spec hEx, ?_⟩
        cases hj : j with
        | zero => simpa [hj, ρ, mem_ball] using hy₁
        | succ l =>
          exact lt_of_not_ge (Nat.find_min hEx (show l < Nat.find hEx by
            rw [← show j = Nat.find hEx from rfl, hj]; exact Nat.lt_succ_self l))
    · exact Or.inr hy₁
  have hAtom : (∫⁻ y in {x}, k y ∂η) = 0 := by
    rw [Measure.restrict_eq_zero.mpr (bessel_trace_no_atom η n hn K hGrowth x), lintegral_zero_measure]
  have hTail : (∫⁻ y in (ball x 1)ᶜ, k y ∂η) ≤ T * η univ := by
    have hPt : ∀ᵐ y ∂η.restrict (ball x 1)ᶜ, k y ≤ T := by
      filter_upwards [ae_restrict_mem (μ := η) measurableSet_ball.compl] with y hy
      exact hFar y (le_of_not_gt hy)
    exact (lintegral_mono_ae hPt).trans (by
      rw [lintegral_const, Measure.restrict_apply_univ]
      exact mul_le_mul_right (measure_mono (subset_univ _)) _)
  calc
    _ = ∫⁻ y in (univ : Set X), k y ∂η := by rw [Measure.restrict_univ]
    _ ≤ ∫⁻ y in ({x} ∪ (⋃ j, A j)) ∪ (ball x 1)ᶜ, k y ∂η :=
      lintegral_mono' (Measure.restrict_mono_set _ hCover) le_rfl
    _ ≤ (∫⁻ y in ({x} ∪ (⋃ j, A j)), k y ∂η) + ∫⁻ y in (ball x 1)ᶜ, k y ∂η :=
      lintegral_union_le _ _ _
    _ ≤ (∫⁻ y in {x}, k y ∂η) + (∫⁻ y in ⋃ j, A j, k y ∂η) + T * η univ :=
      add_le_add (lintegral_union_le _ _ _) hTail
    _ ≤ (∑' j, ENNReal.ofReal (K * 2^s) * q^j) + T * η univ := by
      rw [hAtom, zero_add]
      exact add_le_add ((lintegral_iUnion_le A k).trans (tsum_le_tsum hBound)) le_rfl
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

/-- The integrable singularity and bounded tail give a finite row constant
times the ball-growth constant, uniformly in the testing measure and
the center on a compact metric space. -/
theorem bessel_trace_uniform_singular_row [CompactSpace X]
    (n : ℕ) (hn : 0 < n) (s : ℝ) (hs : 0 ≤ s) (hsn : s < n)
    (D : ℝ≥0∞) (hD : D ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (η : Measure X) (K : ℝ) (x : X) (k : X → ℝ≥0∞),
      0 ≤ K → Measurable k →
      (∀ y r, 0 < r → r ≤ 1 → η (ball y r) ≤ ENNReal.ofReal (K * r^n)) →
      (∀ y, 0 < dist y x → dist y x < 1 → k y ≤ D * ENNReal.ofReal (dist y x ^ (-s))) →
      (∀ y, 1 ≤ dist y x → k y ≤ D) → (∫⁻ y, k y ∂η) ≤ C * ENNReal.ofReal K := by
  obtain ⟨N, hN⟩ := bessel_trace_mass_bound_of_compact (X := X)
  let L := D + 1
  let q := ENNReal.ofReal ((2 : ℝ)^(s - (n : ℝ)))
  let H := (1 - q)⁻¹
  have hq : q < 1 := ENNReal.ofReal_lt_one.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hsn))
  have hH : H ≠ ∞ := ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hq))
  have hL0 : L ≠ 0 := ne_of_gt (by simp [L, pos_iff_ne_zero])
  have hLfin : L ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hD, ENNReal.one_ne_top⟩
  have hDL : D ≤ L := le_self_add
  refine ⟨L * (ENNReal.ofReal (2^s) * H + N), ?_, fun η K x k hK hk hBall hNear hFar => ?_⟩
  · exact ENNReal.mul_ne_top hLfin (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH, ENNReal.natCast_ne_top N⟩)
  let p (y : X) := k y / L
  have hp : Measurable p := by
    simpa only [p, div_eq_mul_inv] using hk.mul_const L⁻¹
  have hNearP (y : X) (hy₀ : 0 < dist y x) (hy₁ : dist y x < 1) :
      p y ≤ ENNReal.ofReal (dist y x ^ (-s)) := by
    let v := ENNReal.ofReal (dist y x ^ (-s))
    have hAux : k y ≤ v * L := (hNear y hy₀ hy₁).trans
      (by simpa only [mul_comm v D] using (mul_le_mul_right hDL v))
    exact (ENNReal.div_le_div_right hAux L).trans_eq (ENNReal.mul_div_cancel_right hL0 hLfin)
  have hFarP (y : X) (hy : 1 ≤ dist y x) : p y ≤ 1 :=
    (ENNReal.div_le_div_right ((hFar y hy).trans hDL) _).trans_eq (ENNReal.div_self hL0 hLfin)
  have hMass : η univ ≤ (N : ℝ≥0∞) * ENNReal.ofReal K := by
    apply hN η
    intro y
    simpa only [one_pow, mul_one] using hBall y 1 zero_lt_one le_rfl
  have hRows := bessel_trace_integral_dyadic η n hn s K hs hK hBall x p 1 hNearP hFarP
  calc
    _ = L * ∫⁻ y, p y ∂η := by
      rw [← lintegral_const_mul _ hp]
      exact lintegral_congr fun y => by
        change k y = L * (k y / L)
        rw [mul_comm L, ENNReal.div_mul_cancel hL0 hLfin]
    _ ≤ L * ((ENNReal.ofReal (K * 2^s) * H) + (N : ℝ≥0∞) * ENNReal.ofReal K) :=
      mul_le_mul_right (hRows.trans (by simpa only [H, q, one_mul] using add_le_add le_rfl hMass)) _
    _ = _ := by rw [ENNReal.ofReal_mul hK]; ring

end YauGap.Spectral
