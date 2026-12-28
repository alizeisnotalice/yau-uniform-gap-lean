module

public import YauGap.Regularity.Ellipticity
public import YauGap.Regularity.Dirichlet
public import YauGap.Regularity.Variations

/-! # Coercivity on small balls in the parameter domain -/

@[expose] public noncomputable section

namespace YauGap.Regularity

open MeasureTheory Geometry Green Set Filter Metric
open scoped ContDiff Topology

variable {n : ℕ} {M : Set (E (n+2))} {U K : Set (E n)} {X : E n → E (n+2)}
    {c : E n} {r d C : ℝ} {f : E n → ℝ}

theorem jetPairing_shift (X : E n → E (n+2)) (x : E n) (a : ℝ) (p : Jet n) :
    jetPairing X (-1) x p p = jetPairing X a x p p + zeroth X (a+1) x * (valueSlot p) ^ 2 := by
  unfold jetPairing zeroth
  ring

theorem integrable_jetPairing (hX : Patch M U X) (hc : IsCompact K) (hk : K ⊆ U)
    (a : ℝ) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) :
    IntegrableOn (fun x => jetPairing X a x (jet f x) (jet f x)) K volume := by
  have hcj : ContinuousOn (jet f) K :=
    fun x hx => (continuousAt_jet (hf x hx)).continuousWithinAt
  exact ((continuousOn_jetPairing hX hk a univ).comp
    (continuousOn_id.prodMk hcj) (fun _ hx => ⟨hx, mem_univ _⟩)).integrableOn_compact hc

theorem lower_bound_helmholtz [CompactSpace K] (hX : Patch M U X) (hk : K ⊆ U)
    (a : ℝ) (hd : ∀ x ∈ K, ∀ p : Jet n, d * ‖p‖ ^ 2 ≤ jetPairing X (-1) x p p)
    (hC : ∀ x ∈ K, zeroth X (a+1) x ≤ C) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) :
    d * ‖jetL2 K f‖ ^ 2 ≤ helmholtz K X a (jetL2 K f) (jetL2 K f) +
      C * ∫ x in K, (f x) ^ 2 := by
  have hc : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hi := integrable_jetPairing hX hc hk a hf
  have hif : IntegrableOn (fun x => f x ^ 2) K volume :=
    (show ContinuousOn f K from
      fun x hx => (hf x hx).continuousAt.continuousWithinAt).pow 2 |>.integrableOn_compact hc
  have hij : IntegrableOn (fun x => ‖jet f x‖ ^ 2) K volume :=
    ((show ContinuousOn (jet f) K from fun x hx => (continuousAt_jet (hf x hx)).continuousWithinAt
      ).norm.pow 2).integrableOn_compact hc
  rw [helmholtz_jetL2 hX hk a hf hf, jetL2_norm_sq hf, ← integral_const_mul, ← integral_const_mul]
  simp_rw [← norm_jet_sq]
  rw [← integral_add hi (hif.const_mul _)]
  apply setIntegral_mono_on (hij.const_mul _) (hi.add (hif.const_mul _)) hc.measurableSet
  intro x hx
  apply (hd x hx (jet f x)).trans
  rw [jetPairing_shift X x a, valueSlot_jet]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (hC x hx) (sq_nonneg _)) _


theorem mass_le_radius_sq_jet (hn : 0 < n) (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ interior (closedBall c r)) :
    (∫ x in closedBall c r, (f x) ^ 2) ≤ 4 * r ^ 2 * ‖jetL2 (closedBall c r) f‖ ^ 2 := by
  have hgrad : Continuous (gradient f) :=
    (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp (hf.continuous_fderiv (by simp))
  have hi : IntegrableOn (fun x => ‖gradient f x‖ ^ 2) (closedBall c r) volume :=
    (hgrad.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall c r)
  have hj : IntegrableOn (fun x => (f x) ^ 2) (closedBall c r) volume :=
    (hf.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall c r)
  refine (dirichlet_ball hn hf (hs.trans interior_subset)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [jetL2_norm_sq (fun _ _ => hf.contDiffAt), integral_add hj hi]
  exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

theorem coercive_helmholtz (hX : Patch M U X) (hn : 0 < n) (hk : closedBall c r ⊆ U)
    (a : ℝ) (hd : 0 < d) (hC : 0 ≤ C)
    (hell : ∀ x ∈ closedBall c r, ∀ p : Jet n, d * ‖p‖ ^ 2 ≤ jetPairing X (-1) x p p)
    (hbound : ∀ x ∈ closedBall c r, zeroth X (a+1) x ≤ C)
    (hr : C * (4 * r ^ 2) ≤ d / 2) :
    IsCoercive (restrictedForm (variations (closedBall c r)).subtypeL
      (helmholtz (closedBall c r) X a)) := by
  refine coercive_on_variations (half_pos hd) ?_
  intro φ hφ hs
  have hp := lower_bound_helmholtz hX hk a hell hbound (fun _ _ => hφ.contDiffAt)
  have hm := mul_le_mul_of_nonneg_left (mass_le_radius_sq_jet hn hφ hs) hC
  rw [← mul_assoc] at hm
  have he := hm.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
  linarith only [hp, he]

theorem exists_coercive_ball (hX : Patch M U X) (hn : 0 < n) (hc : c ∈ U) (a : ℝ) :
    ∃ r : ℝ, 0 < r ∧ closedBall c r ⊆ U ∧
      IsCoercive (restrictedForm (variations (closedBall c r)).subtypeL
        (helmholtz (closedBall c r) X a)) := by
  obtain ⟨R, hR, hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hX.1.mem_nhds hc)
  obtain ⟨d, hd, hell⟩ := jet_ellipticity hX (isCompact_closedBall c R) hK
  have hc' : ContinuousOn (zeroth X (a+1)) (closedBall c R) :=
    fun x hx => (smooth_zeroth hX (hK hx) _).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hc'
  let B := max C 0
  have hB : ∀ x ∈ closedBall c R, zeroth X (a+1) x ≤ B :=
    fun x hx => (le_abs_self _).trans ((hC x hx).trans (le_max_left _ _))
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, B * (4 * r ^ 2) < d / 2 := by
    have hcont : Continuous (fun r : ℝ => B * (4 * r ^ 2)) := by fun_prop
    exact (hcont.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (gt_mem_nhds (by simpa using half_pos hd))
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have hlt' : ∀ᶠ r : ℝ in 𝓝[>] 0, r < R :=
    (eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr, hlt, hsmall⟩ := (hpos.and (hlt'.and hev)).exists
  have hsub := closedBall_subset_closedBall (x := c) hlt.le
  exact ⟨r, hr, hsub.trans hK, coercive_helmholtz hX hn (hsub.trans hK) a hd
    (le_max_right _ _) (fun x hx => hell x (hsub hx)) (fun x hx => hB x (hsub hx)) hsmall.le⟩

end YauGap.Regularity
