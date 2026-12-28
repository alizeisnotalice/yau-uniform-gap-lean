module

public import YauGap.Regularity.PullbackPairing
public import YauGap.Regularity.Coercive
public import YauGap.RayleighHilbert

/-! # Restriction of strong Sobolev limits to compact coordinate sets -/

@[expose] public noncomputable section

namespace YauGap.Regularity

open MeasureTheory Filter Function Set Geometry
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ} {M : Set (E (n+2))} {U K : Set (E n)} {X : E n → E (n+2)}
    {f g : E (n+2) → ℝ} [CompactSpace K]

theorem bound_pullback (hM : Hypersurface M) (h : Patch M U X) (hk : K ⊆ U)
    {d : ℝ} (hd : ∀ x ∈ K, ∀ p : Jet n, d * ‖p‖ ^ 2 ≤ jetPairing X (-1) x p p)
    (hf : ContDiff ℝ ∞ f) :
    d * ‖jetL2 K (f ∘ X)‖ ^ 2 ≤ dirichletEnergy M f + surfaceMass M f := by
  have hb := lower_bound_helmholtz h hk (-1) hd (C := 0) (by simp [zeroth])
    (smooth_comp_chart h hk hf)
  rw [zero_mul, add_zero, helmholtz_pullback hM h hk (-1) hf hf] at hb
  have hp : 0 ≤ᵐ[surfaceMeasure M] surfacePairing M (-1) f f := by
    apply Eventually.of_forall
    intro x
    rw [Pi.zero_apply, surfacePairing, real_inner_self_eq_norm_sq, neg_one_mul,
      neg_mul, sub_neg_eq_add, ← sq]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine hb.trans ((setIntegral_le_integral (integrable_surfacePairing hM (-1) hf hf) hp).trans ?_)
  rw [integral_surfacePairing hM (-1) hf hf, dirichletForm_self, surfaceInner_self,
    neg_one_mul, sub_neg_eq_add]

theorem bound_pullback_sub (hM : Hypersurface M) (h : Patch M U X) (hk : K ⊆ U)
    {d : ℝ} (hd : ∀ x ∈ K, ∀ p : Jet n, d * ‖p‖ ^ 2 ≤ jetPairing X (-1) x p p)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    d * ‖jetL2 K (f ∘ X) - jetL2 K (g ∘ X)‖ ^ 2 ≤
      ‖surfaceGradientL2 hM f (hf.of_le (by simp)) -
        surfaceGradientL2 hM g (hg.of_le (by simp))‖ ^ 2 +
      ‖surfaceL2 hM f hf.continuous - surfaceL2 hM g hg.continuous‖ ^ 2 := by
  rw [surfaceL2_norm_sub_sq, surfaceGradientL2_norm_sub_sq,
    ← jetL2_sub (smooth_comp_chart h hk hf) (smooth_comp_chart h hk hg)]
  have hfg := bound_pullback hM h hk hd (f := fun x => f x - g x) (hf.sub hg)
  simpa only [comp_def] using hfg


theorem exists_pullback_limit (hM : Hypersurface M) (h : Patch M U X) (hk : K ⊆ U)
    (s : ℕ → E (n+2) → ℝ) (hs : ∀ j, ContDiff ℝ ∞ (s j))
    {u : Lp ℝ 2 (surfaceMeasure M)} {v : Lp (E (n+2)) 2 (surfaceMeasure M)}
    (hu : Tendsto (fun j => surfaceL2 hM (s j) (hs j).continuous) atTop (𝓝 u))
    (hv : Tendsto (fun j => surfaceGradientL2 hM (s j) ((hs j).of_le (by simp))) atTop (𝓝 v)) :
    ∃ p : JetSpace K, Tendsto (fun j => jetL2 K (s j ∘ X)) atTop (𝓝 p) := by
  obtain ⟨d, hd, hell⟩ := jet_ellipticity h (isCompact_iff_compactSpace.mpr inferInstance) hk
  let J (j : ℕ) := jetL2 K (s j ∘ X)
  let A (j : ℕ) := surfaceGradientL2 hM (s j) ((hs j).of_le (by simp))
  let B (j : ℕ) := surfaceL2 hM (s j) (hs j).continuous
  have hh : Tendsto (fun p : ℕ × ℕ =>
      (‖A p.1 - A p.2‖ ^ 2 + ‖B p.1 - B p.2‖ ^ 2) / d) atTop (𝓝 0) := by
    have ha := (cauchySeq_iff_tendsto_dist_atTop_0.mp hv.cauchySeq).pow 2
    have hb := (cauchySeq_iff_tendsto_dist_atTop_0.mp hu.cauchySeq).pow 2
    simpa [A, B, dist_eq_norm] using (ha.add hb).div_const d
  have hsq : Tendsto (fun p : ℕ × ℕ => ‖J p.1 - J p.2‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => sq_nonneg _) (fun p =>
        (le_div_iff₀' hd).mpr (bound_pullback_sub hM h hk hell (hs p.1) (hs p.2)))
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  have hroot : Tendsto (fun p : ℕ × ℕ => Real.sqrt (‖J p.1 - J p.2‖ ^ 2))
      atTop (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_zero] at hroot
  exact hroot.congr fun p => by rw [Real.sqrt_sq (norm_nonneg _), dist_eq_norm]

end YauGap.Regularity
