module

public import YauGap.Robin.WallMass

/-! # Strong convergence and identification of local wall traces -/

@[expose] public noncomputable section

open MeasureTheory Filter Function Set
open scoped ContDiff Topology

namespace YauGap.Robin

open Regularity

variable {n : ℕ} {M : Set (E (n+2))} {U D : Set (E n)} {Y : E n → E (n+2)}
    [CompactSpace D]

theorem wall_pullback_sub (hM : Hypersurface M) (hY : Patch M U Y) (hD : D ⊆ U)
    {d : ℝ} (hd : ∀ x ∈ D, d ≤ Area.jacobian Y x)
    {f g : E (n+2) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    d * ‖valL2 D (f ∘ Y) - valL2 D (g ∘ Y)‖ ^ 2 ≤
      ‖surfaceL2 hM f hf.continuous - surfaceL2 hM g hg.continuous‖ ^ 2 := by
  rw [surfaceL2_norm_sub_sq, ← valL2_sub (smooth_comp_chart hY hD hf) (smooth_comp_chart hY hD hg)]
  exact wall_pullback_bound hM hY hD hd (a := fun x => f x - g x) (hf.sub hg)

theorem wall_pullback_limit (hM : Hypersurface M) (hY : Patch M U Y) (hD : D ⊆ U)
    (s : ℕ → E (n+2) → ℝ) (hs : ∀ j, ContDiff ℝ ∞ (s j))
    {u : Lp ℝ 2 (surfaceMeasure M)}
    (hu : Tendsto (fun j => surfaceL2 hM (s j) (hs j).continuous) atTop (𝓝 u)) :
    ∃ p : ValueSpace D, Tendsto (fun j => valL2 D (s j ∘ Y)) atTop (𝓝 p) := by
  obtain ⟨d, hd, hell⟩ := positive_jacobian hY (isCompact_iff_compactSpace.mpr inferInstance) hD
  let J (j : ℕ) := valL2 D (s j ∘ Y)
  let B (j : ℕ) := surfaceL2 hM (s j) (hs j).continuous
  have hh : Tendsto (fun p : ℕ × ℕ => ‖B p.1 - B p.2‖ ^ 2 / d) atTop (𝓝 0) := by
    have hb := (cauchySeq_iff_tendsto_dist_atTop_0.mp hu.cauchySeq).pow 2
    simpa [B, dist_eq_norm] using hb.div_const d
  have hsq : Tendsto (fun p : ℕ × ℕ => ‖J p.1 - J p.2‖ ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ => sq_nonneg _) (fun p =>
        (le_div_iff₀' hd).mpr (wall_pullback_sub hM hY hD hell (hs p.1) (hs p.2)))
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  have hroot : Tendsto (fun p : ℕ × ℕ => Real.sqrt (‖J p.1 - J p.2‖ ^ 2))
      atTop (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_zero] at hroot
  exact hroot.congr fun p => by rw [Real.sqrt_sq (norm_nonneg _), dist_eq_norm]

theorem wall_pullback_ae
    (hM : Hypersurface M) (h : Patch M U Y) (hk : D ⊆ U)
    (s : ℕ → E (n + 2) → ℝ) (hs : ∀ j, ContDiff ℝ ∞ (s j))
    {p : ValueSpace D} {u : Lp ℝ 2 (surfaceMeasure M)}
    (hp : Tendsto (fun j => valL2 D (s j ∘ Y)) atTop (𝓝 p))
    (hu : Tendsto (fun j => surfaceL2 hM (s j) (hs j).continuous) atTop (𝓝 u)) :
    ∀ᵐ x : D ∂jetMeasure D, p x = u (Y x) := by
  have hD : IsCompact D := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨k, hk', hsurf⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have hsurfrep : ∀ᵐ y ∂surfaceMeasure M,
      ∀ j, surfaceL2 hM (s j) (hs j).continuous y = s j y :=
    ae_all_iff.mpr fun j => surfaceL2_ae hM (s j) (hs j).continuous
  have hsurf' : ∀ᵐ y ∂surfaceMeasure M, Tendsto (fun j => s (k j) y) atTop (𝓝 (u y)) := by
    filter_upwards [hsurf, hsurfrep] with y hy heq
    exact hy.congr (fun j => heq (k j))
  have hparam : ∀ᵐ x : D ∂jetMeasure D, Tendsto (fun j => s (k j) (Y x)) atTop (𝓝 (u (Y x))) :=
    ae_pullback_jetMeasure h hD.measurableSet hk hsurf'
  obtain ⟨l, hl, hjet⟩ := (tendstoInMeasure_of_tendsto_Lp (hp.comp hk'.tendsto_atTop)).exists_seq_tendsto_ae
  have hrep : ∀ᵐ x : D ∂jetMeasure D, ∀ j, valL2 D (s j ∘ Y) x = s j (Y x) :=
    ae_all_iff.mpr fun j => valL2_ae (smooth_comp_chart h hk (hs j))
  filter_upwards [hparam, hjet, hrep] with x hux hpx he
  have hp' : Tendsto (fun j => s (k (l j)) (Y x)) atTop (𝓝 (p x)) :=
    hpx.congr fun j => he (k (l j))
  exact tendsto_nhds_unique hp' (hux.comp hl.tendsto_atTop)

end YauGap.Robin
