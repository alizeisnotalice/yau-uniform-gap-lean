module

public import YauGap.Spectral.NormalChainLogBeta
public import YauGap.Spectral.NormalChainSlowExponent
public import YauGap.Spectral.Selection

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace YauGap.Spectral

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The same finite positive-endpoint powers acting on the invariant
form domain. The argument is the logarithm of the positive frequency. -/
noncomputable def normalChainLiftedFilter (P R : ℝ → G →ₗ[ℝ] G)
    (t : ℝ) (p : ℕ) (j : ℤ) (u : G) : G :=
  normalChainBalanced (P t) (R t) p ((p : ℤ)-j).toNat ((p : ℤ)+j).toNat u

omit [CompleteSpace H] in
private theorem normal_chain_iterate_intertwined (e : G →ₗ[ℝ] H)
    (A : G → G) (A' : H → H) (hA : ∀ x, e (A x) = A' (e x)) (k : ℕ) (x : G) :
    e (A^[k] x) = A'^[k] (e x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', hA, ih, Function.iterate_succ_apply']

theorem normal_chain_lifted_filter_eq (T : Normal.PositiveCompact H) (e : G →ₗ[ℝ] H)
    (P R : ℝ → G →ₗ[ℝ] G)
    (hP : ∀ t x, e (P t x) = T.P (Real.exp t)⁻¹ (e x))
    (hR : ∀ t x, e (R t x) = T.R (Real.exp t)⁻¹ (e x))
    (t : ℝ) (p : ℕ) (j : ℤ) (u : G) :
    e (normalChainLiftedFilter P R t p j u) = normalChainResolventFilter T (Real.exp t)⁻¹ p j (e u) := by
  simp only [normalChainLiftedFilter, normalChainResolventFilter, normalChainBalanced, map_smul]
  rw [normal_chain_iterate_intertwined e (P t) (T.P (Real.exp t)⁻¹) (hP t),
    normal_chain_iterate_intertwined e (R t) (T.R (Real.exp t)⁻¹) (hR t)]
  rfl

/-- One-frequency beta selection on an invariant form domain, with the
true compact inverse on the Hilbert space. The input is only the
mixed-defect-derived intrinsic integral estimate on the form domain. -/
theorem normal_chain_choose_log_frequency (T : Normal.PositiveCompact H)
    (e : G →ₗ[ℝ] H) (P R : ℝ → G →ₗ[ℝ] G)
    (hP : ∀ t x, e (P t x) = T.P (Real.exp t)⁻¹ (e x))
    (hR : ∀ t x, e (R t x) = T.R (Real.exp t)⁻¹ (e x))
    (B : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (hB : ∀ x, 0 ≤ defect B x)
    (v : G) (hv : ‖e v‖ = 1) (p : ℕ) (hp : 2 ≤ p)
    (hI : Integrable fun t : ℝ =>
      defect B (normalChainLiftedFilter P R t p 0 v) +
        defect B (normalChainLiftedFilter P R t p 1 v))
    (hIbound : (∫ t, defect B (normalChainLiftedFilter P R t p 0 v) +
      defect B (normalChainLiftedFilter P R t p 1 v)) ≤ (16 : ℝ)^p * defect B v) :
    ∃ (t : ℝ) (g q : G), ‖e g‖ = 1 ∧ T.op (e q) = (Real.exp t)⁻¹ • e g ∧
      defect B g + defect B q + ‖e q - e g‖^2 ≤
        2 * ((16 : ℝ)^p / normalChainBetaMass p * defect B v + normalChainBetaMismatch p) := by
  let g₀ (t : ℝ) := normalChainLiftedFilter P R t p 0 v
  let q₀ (t : ℝ) := normalChainLiftedFilter P R t p 1 v
  let W (t : ℝ) := ‖e (g₀ t)‖^2
  let A (t : ℝ) := defect B (g₀ t) + defect B (q₀ t)
  let M (t : ℝ) := ‖e (q₀ t) - e (g₀ t)‖^2
  let D (t : ℝ) := A t + M t
  have hg (t : ℝ) : e (g₀ t) = normalChainResolventFilter T (Real.exp t)⁻¹ p 0 (e v) :=
    normal_chain_lifted_filter_eq T e P R hP hR t p 0 v
  have hq (t : ℝ) : e (q₀ t) = normalChainResolventFilter T (Real.exp t)⁻¹ p 1 (e v) :=
    normal_chain_lifted_filter_eq T e P R hP hR t p 1 v
  have hW : Integrable W ∧ (∫ t, W t) = normalChainBetaMass p := by
    simpa only [W, hg, hv, one_pow, mul_one] using normal_chain_filter_log_mass T (e v) p hp
  have hM : Integrable M ∧
      (∫ t, M t) = normalChainBetaMismatch p * normalChainBetaMass p := by
    simpa only [M, hq, hg, hv, one_pow, mul_one] using normal_chain_filter_log_mismatch T (e v) p hp
  have hPos : 0 < normalChainBetaMass p := scalarFilter_mass_pos p hp
  have hWpos : 0 < ∫ t, W t := by rwa [hW.2]
  have hD : Integrable D := hI.add hM.1
  have hD₀ (t : ℝ) : 0 ≤ D t :=
    add_nonneg (add_nonneg (hB (g₀ t)) (hB (q₀ t))) (sq_nonneg _)
  obtain ⟨t, htW, htD⟩ := exists_defect_ratio_le_twice_mean volume D W hD hW.1 hD₀
    (fun _ => sq_nonneg _) hWpos
  let a := ‖e (g₀ t)‖
  have ha : 0 < a := lt_of_le_of_ne (norm_nonneg _) (by
    intro h
    have hz : W t = 0 := by change a^2 = 0; rw [← h, zero_pow (by norm_num)]
    exact htW.ne' hz)
  let g := a⁻¹ • g₀ t
  let q := a⁻¹ • q₀ t
  have lh : ‖e g‖ = 1 := by
    rw [show e g = a⁻¹ • e (g₀ t) from map_smul e _ _, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact inv_mul_cancel₀ ha.ne'
  have hStep : T.op (e (q₀ t)) = (Real.exp t)⁻¹ • e (g₀ t) := by
    rw [hq, hg]
    exact normal_chain_resolvent_step T (inv_pos.mpr (Real.exp_pos t)) p
      (j := 0) (by omega) (by omega) (e v)
  have hStep' : T.op (e q) = (Real.exp t)⁻¹ • e g := by
    dsimp only [g, q]
    rw [map_smul, map_smul, hStep, map_smul, smul_comm]
  refine ⟨t, g, q, lh, hStep', ?_⟩
  have hRatio : defect B g + defect B q + ‖e q - e g‖^2 = D t / W t := by
    have hDiff : e q - e g = a⁻¹ • (e (q₀ t) - e (g₀ t)) := by
      dsimp only [g, q]
      rw [map_smul, map_smul, smul_sub]
    rw [hDiff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ha).le, mul_pow]
    change defect B (a⁻¹ • g₀ t) + defect B (a⁻¹ • q₀ t) +
      (a⁻¹)^2 * M t = (A t + M t) / a^2
    rw [defect_smul, defect_smul, div_eq_mul_inv, ← inv_pow]
    dsimp only [A]
    ring
  have hIntegrated : (∫ t, D t) ≤
      (16 : ℝ)^p * defect B v + normalChainBetaMismatch p * normalChainBetaMass p := by
    change (∫ t, A t + M t) ≤ _
    rw [integral_add hI hM.1, hM.2]
    exact add_le_add hIbound le_rfl
  rw [hRatio]
  refine htD.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [hW.2]
  refine (div_le_div_of_nonneg_right hIntegrated hPos.le).trans_eq ?_
  rw [add_div, mul_div_cancel_right₀ _ hPos.ne']
  congr 1
  ring

theorem normal_chain_beta_mismatch_tendsto :
    Tendsto normalChainBetaMismatch atTop (𝓝 0) := by
  have hUpper : Tendsto (fun p : ℕ => (5 : ℝ) / (p : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hLow : ∀ᶠ p : ℕ in atTop, 0 ≤ normalChainBetaMismatch p :=
    (eventually_ge_atTop 2).mono fun p hp => normal_chain_beta_mismatch_nonneg p hp
  apply squeeze_zero' hLow _ hUpper
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with p hp
  have hp' : 2 ≤ (p : ℝ) := by exact_mod_cast hp
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hMul : (p : ℝ)*(p : ℝ) ≤ (2*(p : ℝ)-1)*(2*(p : ℝ)-2) :=
    mul_le_mul (by linarith) (by linarith) hp₀.le (by linarith)
  unfold normalChainBetaMismatch
  apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) hp₀).mpr
  exact (mul_le_mul_of_nonneg_right (show 4*(p : ℝ)+2 ≤ 5*(p : ℝ) by linarith) hp₀.le).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hMul (by norm_num : (0 : ℝ) ≤ 5))

/-- The scalar error bound in the deterministic choice tends to zero
for a slowly growing integer exponent. -/
theorem normal_chain_slow_beta_budget (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) :
    ∃ p : ℕ → ℕ, (∀ i, 2 ≤ p i) ∧ Tendsto p atTop atTop ∧
      Tendsto (fun i => 2 * ((16 : ℝ)^(p i) / normalChainBetaMass (p i) * e i +
        normalChainBetaMismatch (p i))) atTop (𝓝 0) := by
  obtain ⟨p, hp, hP, hB⟩ := normal_chain_slow_exponent e he
    (fun p => (16 : ℝ)^p / normalChainBetaMass p)
  refine ⟨p, hp, hP, ?_⟩
  simpa only [Function.comp_def, add_zero, mul_zero] using
    (hB.add (normal_chain_beta_mismatch_tendsto.comp hP)).const_mul 2

end YauGap.Spectral
