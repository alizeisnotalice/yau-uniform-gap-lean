module

public import YauGap.Harmonic.MollifierL1
public import YauGap.Harmonic.CoordinateSobolev
public import YauGap.Harmonic.ConvexSmoothLimit

/-! # Closed-side regularity by mollifying after contraction into the interior -/

@[expose] public noncomputable section

open scoped BigOperators ContDiff Distributions MeasureTheory Topology
open Filter Function MeasureTheory Set Metric TopologicalSpace

namespace YauGap.Harmonic

open Geometry

variable {n : ℕ} {W : Opens (E n)} {K : Set (E n)}

private theorem iteratedFDeriv_affine_apply {f : E n → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ℝ) (b x : E n) (k : ℕ) (v : Fin k → E n) :
    iteratedFDeriv ℝ k (fun y => f (a • y + b)) x v =
      a^k * iteratedFDeriv ℝ k f (a • x+b) v := by
  let A : E n →L[ℝ] E n := a • ContinuousLinearMap.id ℝ (E n)
  have hs : ContDiff ℝ ∞ (fun y => f (y+b)) := hf.comp (contDiff_id.add contDiff_const)
  change iteratedFDeriv ℝ k ((fun y => f (y+b)) ∘ A) x v = _
  rw [A.iteratedFDeriv_comp_right hs x (by simp), ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [iteratedFDeriv_comp_add_right]
  change iteratedFDeriv ℝ k f (a • x+b) (fun i => a • v i) = _
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp [smul_eq_mul]

private theorem tendsto_scaled_L1 {g : E n → ℝ} (hg : Integrable g)
    {u : ℕ → E n → ℝ} (hu : ∀ j, IntegrableOn (u j) K)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 1)) (hcb : ∀ j, |c j| ≤ 1)
    (h : Tendsto (fun j => ∫ x in K, ‖u j x-g x‖) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x in K, ‖c j * u j x-g x‖) atTop (𝓝 0) := by
  have hb : Tendsto (fun j => (∫ x in K, ‖u j x-g x‖) + |c j-1| * ∫ x in K, ‖g x‖)
      atTop (𝓝 0) := by
    simpa using h.add ((hc.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs.mul_const (∫ x in K, ‖g x‖))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
  · intro j
    exact integral_nonneg fun _ => norm_nonneg _
  · intro j
    dsimp only
    have hI : IntegrableOn (fun x => ‖u j x-g x‖) K volume := ((hu j).sub hg.integrableOn).norm
    rw [← integral_const_mul, ← integral_add hI (hg.norm.integrableOn.const_mul _)]
    apply integral_mono ((hu j).const_mul _ |>.sub hg.integrableOn).norm
      (((hu j).sub hg.integrableOn).norm.add (hg.norm.integrableOn.const_mul _))
    intro x
    change ‖c j * u j x-g x‖ ≤ ‖u j x-g x‖ + |c j-1| * ‖g x‖
    rw [show c j * u j x-g x = c j*(u j x-g x)+(c j-1)*g x by ring]
    exact (norm_add_le _ _).trans (by
      rw [norm_mul, norm_mul, Real.norm_eq_abs (c j), Real.norm_eq_abs (c j-1)]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hcb j)) le_rfl)

private theorem integral_norm_sub_tendsto_zero {u : ℕ → E n → ℝ} {g : E n → ℝ}
    (hu : ∀ j, IntegrableOn (u j) K) (hg : IntegrableOn g K)
    (ht : Tendsto (fun j => ∫ x in K, ‖u j x-g x‖) atTop (𝓝 0)) :
    Tendsto (fun z : ℕ × ℕ => ∫ x in K, ‖u z.1 x-u z.2 x‖) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun z : ℕ × ℕ => ∫ x in K, ‖u z.1 x-g x‖) atTop (𝓝 0) :=
    ht.comp (by rw [← prod_atTop_atTop_eq]; exact tendsto_fst)
  have h₂ : Tendsto (fun z : ℕ × ℕ => ∫ x in K, ‖u z.2 x-g x‖) atTop (𝓝 0) :=
    ht.comp (by rw [← prod_atTop_atTop_eq]; exact tendsto_snd)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using h₁.add h₂) (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
  intro z
  dsimp only
  have hI₁ : IntegrableOn (fun x => ‖u z.1 x-g x‖) K volume := ((hu z.1).sub hg).norm
  have hI₂ : IntegrableOn (fun x => ‖u z.2 x-g x‖) K volume := ((hu z.2).sub hg).norm
  rw [← integral_add hI₁ hI₂]
  refine integral_mono ((hu z.1).sub (hu z.2)).norm (((hu z.1).sub hg).norm.add ((hu z.2).sub hg).norm) ?_
  intro x
  change ‖u z.1 x-u z.2 x‖ ≤ ‖u z.1 x-g x‖ + ‖u z.2 x-g x‖
  rw [norm_sub_rev (u z.2 x) (g x)]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

private theorem ae_eq_of_uniform_L1_limit (hK : IsCompact K) {s : ℕ → E n → ℝ} {f g : E n → ℝ}
    (hf : ContinuousOn f K) (hg : IntegrableOn g K) (hs : ∀ j, ContinuousOn (s j) K)
    (hU : TendstoUniformlyOn s f atTop K)
    (hL : Tendsto (fun j => ∫ x in K, ‖s j x-g x‖) atTop (𝓝 0)) :
    g =ᵐ[volume.restrict K] f := by
  have hiF : IntegrableOn f K volume := hf.integrableOn_compact hK
  have hiS (j : ℕ) : IntegrableOn (s j) K volume := (hs j).integrableOn_compact hK
  have hE : Tendsto (fun j => ∫ x in K, ‖f x-s j x‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := ε / (volume.real K+1)
    have hd : 0 < δ := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU δ hd] with j hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have hiDiff : IntegrableOn (fun x => ‖f x-s j x‖) K volume := (hiF.sub (hiS j)).norm
    have h := setIntegral_mono_on hiDiff
      (integrableOn_const (C := δ) hK.measure_lt_top.ne) hK.measurableSet
      (fun x hx => by simpa only [dist_eq_norm] using (hj x hx).le)
    rw [setIntegral_const, smul_eq_mul] at h
    refine h.trans_lt ?_
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have hz : (∫ x in K, ‖f x-g x‖) ≤ 0 := by
    have he : Tendsto (fun j => (∫ x in K, ‖f x-s j x‖) + ∫ x in K, ‖s j x-g x‖)
        atTop (𝓝 0) := by simpa only [add_zero] using hE.add hL
    apply le_of_tendsto_of_tendsto tendsto_const_nhds he
    filter_upwards [] with j
    change (∫ x in K, ‖f x-g x‖) ≤ (∫ x in K, ‖f x-s j x‖) + ∫ x in K, ‖s j x-g x‖
    have hI₁ : IntegrableOn (fun x => ‖f x-s j x‖) K volume := (hiF.sub (hiS j)).norm
    have hI₂ : IntegrableOn (fun x => ‖s j x-g x‖) K volume := ((hiS j).sub hg).norm
    rw [← integral_add hI₁ hI₂]
    exact integral_mono (hiF.sub hg).norm (hI₁.add hI₂)
      (fun x => norm_sub_le_norm_sub_add_norm_sub _ _ _)
  have he := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) (hiF.sub hg).norm).mp
    (le_antisymm hz (integral_nonneg fun _ => norm_nonneg _))
  filter_upwards [he] with x hx
  exact (sub_eq_zero.mp (norm_eq_zero.mp hx)).symm

/-- With all coordinate derivatives represented in L¹ on the open side, the
regularized functions converge smoothly all the way to the closed convex region. -/
theorem convex_smooth_of_coordinate_sobolev_mollifiers
    (hK : IsCompact K) (hconv : Convex ℝ K) (hvol : 0 < volume.real K)
    (hinter : (interior K).Nonempty) {D : ℝ} (hD : 0 ≤ D)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖x-y‖ ≤ D)
    {f : E n → ℝ} (hf : Integrable f) {g : (k : ℕ) → (Fin k → Fin n) → E n → ℝ}
    (hg : ∀ k α, Integrable (g k α))
    (h : ∀ k α, coordinateDistribution (Distribution.ofFun W f volume ⊤) k α =
      Distribution.ofFun W (g k α) volume ⊤)
    (ρ : ℕ → ContDiffBump (0 : E n)) (a : ℕ → ℝ) (b : ℕ → E n)
    (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 0))
    (ha2 : ∀ j, 1/2 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (hρ : Tendsto (fun j => (ρ j).rOut) atTop (𝓝 0))
    (hroom : ∀ j x, x ∈ K → ∃ R > (ρ j).rOut, closedBall (a j • x+b j) R ⊆ W) :
    ∃ u, ContDiffOn ℝ ∞ u K ∧ f =ᵐ[volume.restrict K] u := by
  let B (j : ℕ) := (ρ j).normed (volume : Measure (E n))
  let S (j : ℕ) (x : E n) := a j • x+b j
  let s (j : ℕ) (x : E n) := mollify (B j) f (S j x)
  have hs0 (j : ℕ) : ContDiff ℝ ∞ (mollify (B j) f) :=
    contDiff_mollify (ρ j).contDiff_normed (ρ j).hasCompactSupport_normed hf.locallyIntegrable
  have hs (j : ℕ) : ContDiff ℝ ∞ (s j) := by
    have hS : ContDiff ℝ ∞ (S j) := by
      change ContDiff ℝ ∞ (fun x : E n => a j • x + b j)
      fun_prop
    exact (hs0 j).comp hS
  have hB (j : ℕ) : Integrable (B j) :=
    (ρ j).continuous_normed.integrable_of_hasCompactSupport (ρ j).hasCompactSupport_normed
  let A (k : ℕ) (α : Fin k → Fin n) (j : ℕ) (x : E n) :=
    iteratedFDeriv ℝ k (s j) x (fun i => coordinateVector (α i))
  have hAi (k : ℕ) (α : Fin k → Fin n) (j : ℕ) : IntegrableOn (A k α j) K :=
    ((((hs j).continuous_iteratedFDeriv (m := k) (by simp)).eval_const
      (fun i => coordinateVector (α i))).continuousOn).integrableOn_compact hK
  have hA (k : ℕ) (α : Fin k → Fin n) (j : ℕ) :
      EqOn (A k α j) (fun x => (a j)^k * mollify (B j) (g k α) (S j x)) K := by
    intro x hx
    obtain ⟨R,hR,hW⟩ := hroom j x hx
    change iteratedFDeriv ℝ k (fun x => mollify (B j) f (a j • x+b j)) x _ = _
    rw [iteratedFDeriv_affine_apply (hs0 j)]
    exact congrArg ((a j)^k * ·) (iteratedFDeriv_mollify_coordinate hg hf h (ρ j) k α hR hW)
  have hL (k : ℕ) (α : Fin k → Fin n) :
      Tendsto (fun j => ∫ x in K, ‖A k α j x-g k α x‖) atTop (𝓝 0) := by
    have hi (j : ℕ) : IntegrableOn (fun x => mollify (B j) (g k α) (S j x)) K :=
      (((integrable_mollify (hB j) (hg k α)).comp_add_right (b j)).comp_smul
        (show a j ≠ 0 by linarith [ha2 j])).integrableOn
    have ha0 (j : ℕ) : 0 ≤ a j := by linarith [ha2 j]
    have hpow (j : ℕ) : |(a j)^k| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg (ha0 j) _)]
      exact pow_le_one₀ (ha0 j) (ha1 j)
    have ht := tendsto_scaled_L1 (hg k α) hi (by simpa using ha.pow k) hpow
      (tendsto_mollify_affine_L1 hK (hg k α) ρ a b ha hb ha2 hρ)
    apply ht.congr
    intro j
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [hA k α j hx]
  have hC (k : ℕ) : Tendsto
      (fun z : ℕ × ℕ => ∫ x in K, ‖iteratedFDeriv ℝ k (s z.1) x-iteratedFDeriv ℝ k (s z.2) x‖)
        atTop (𝓝 0) := by
    have he := tendsto_finsetSum (Finset.univ : Finset (Fin k → Fin n))
      (fun α _ => integral_norm_sub_tendsto_zero (hAi k α) (hg k α).integrableOn (hL k α))
    simp only [Finset.sum_const_zero] at he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    intro z
    change (∫ x in K, ‖iteratedFDeriv ℝ k (s z.1) x-iteratedFDeriv ℝ k (s z.2) x‖) ≤
      ∑ α : Fin k → Fin n, ∫ x in K, ‖A k α z.1 x-A k α z.2 x‖
    have hi (α : Fin k → Fin n) : IntegrableOn (fun x => ‖A k α z.1 x-A k α z.2 x‖) K volume :=
      ((hAi k α z.1).sub (hAi k α z.2)).norm
    rw [← integral_finsetSum _ (fun α _ => hi α)]
    apply integral_mono
    · exact (((((hs z.1).continuous_iteratedFDeriv (m := k) (by simp)).sub
        ((hs z.2).continuous_iteratedFDeriv (m := k) (by simp))).norm.continuousOn).integrableOn_compact hK)
    · exact integrable_finsetSum _ (fun α _ => hi α)
    · intro x
      exact norm_multilinear_le_coordinate_sum _
  obtain ⟨u, hu, hU⟩ := exists_contDiffOn_of_convex_jet_cauchy hs hK hconv hvol hinter hD hdiam hC
  exact ⟨u, hu, ae_eq_of_uniform_L1_limit hK hu.continuousOn hf.integrableOn
    (fun j => (hs j).continuous.continuousOn) hU (tendsto_mollify_affine_L1 hK hf ρ a b ha hb ha2 hρ)⟩

end YauGap.Harmonic
