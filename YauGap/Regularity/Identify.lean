module

public import YauGap.Regularity.Coefficients
public import YauGap.Regularity.TranslationCutoff
public import YauGap.Area.Integral
public import YauGap.RayleighHilbert
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public noncomputable section

open scoped ContDiff MeasureTheory Topology
open Filter Function MeasureTheory Set

namespace YauGap.Regularity

variable {n : ℕ} {M : Set (E (n + 2))} {K U : Set (E n)} {X : E n → E (n + 2)}

/-- The scalar component of a coordinate jet in `L²`. -/
def jetValueL2 (K : Set (E n)) : JetSpace K →L[ℝ] Lp ℝ 2 (jetMeasure K) :=
  valueSlot.compLpL 2 (jetMeasure K)

theorem jetValueL2_ae (p : JetSpace K) :
    (jetValueL2 K p : K → ℝ) =ᵐ[jetMeasure K] fun x => valueSlot (p x) :=
  valueSlot.coeFn_compLpL p

private theorem volume_restrict_ac_chartMeasure (h : Patch M U X)
    (hK : MeasurableSet K) (hk : K ⊆ U) : volume.restrict K ≪ Area.chartMeasure X K := by
  have hreg := Area.regular_of_patch h
  have hd : AEMeasurable (fun x => ENNReal.ofReal (Area.jacobian X x)) (volume.restrict K) :=
    ((Area.continuousOn_jacobian hreg).mono hk).aemeasurable hK |>.ennreal_ofReal
  apply withDensity_absolutelyContinuous' hd
  filter_upwards [ae_restrict_mem (μ := volume) hK] with x hx
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (Area.jacobian_pos hreg (hk hx)))

/-- An almost-everywhere property on the surface pulls back to coordinate volume. The
Jacobian is positive on the regular chart, so the pullback loses no parameter points of
positive volume. -/
theorem ae_pullback_jetMeasure (h : Patch M U X) (hK : MeasurableSet K) (hk : K ⊆ U)
    {P : E (n + 2) → Prop} (hP : ∀ᵐ y ∂surfaceMeasure M, P y) :
    ∀ᵐ x : K ∂jetMeasure K, P (X x) := by
  have hImg : ∀ᵐ y ∂(surfaceMeasure M).restrict (X '' K), P y :=
    hP.filter_mono (ae_mono Measure.restrict_le_self)
  rw [Area.surfaceMeasure_chart h hK hk] at hImg
  have hChart : ∀ᵐ x ∂Area.chartMeasure X K, P (X x) :=
    ae_of_ae_map (Area.aemeasurable_chart (Area.regular_of_patch h) hK hk) hImg
  exact (ae_restrict_iff_subtype hK).1 ((volume_restrict_ac_chartMeasure h hK hk).ae_le hChart)

/-- The scalar part of a strong limit of coordinate jets is the pullback of the strong
surface limit of the same smooth functions. -/
theorem jet_value_ae_of_surfaceL2_tendsto [CompactSpace K]
    (hM : Hypersurface M) (h : Patch M U X) (hk : K ⊆ U)
    (s : ℕ → E (n + 2) → ℝ) (hs : ∀ j, ContDiff ℝ ∞ (s j))
    {p : JetSpace K} {u : Lp ℝ 2 (surfaceMeasure M)}
    (hp : Tendsto (fun j => jetL2 K (s j ∘ X)) atTop (𝓝 p))
    (hu : Tendsto (fun j => surfaceL2 hM (s j) (hs j).continuous) atTop (𝓝 u)) :
    ∀ᵐ x : K ∂jetMeasure K, valueSlot (p x) = u (X x) := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨k, hk', hsurf⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have hsurfrep : ∀ᵐ y ∂surfaceMeasure M,
      ∀ j, surfaceL2 hM (s j) (hs j).continuous y = s j y :=
    ae_all_iff.mpr fun j => surfaceL2_ae hM (s j) (hs j).continuous
  have hsurf' : ∀ᵐ y ∂surfaceMeasure M, Tendsto (fun j => s (k j) y) atTop (𝓝 (u y)) := by
    filter_upwards [hsurf, hsurfrep] with y hy heq
    exact hy.congr (fun j => heq (k j))
  have hparam : ∀ᵐ x : K ∂jetMeasure K, Tendsto (fun j => s (k j) (X x)) atTop (𝓝 (u (X x))) :=
    ae_pullback_jetMeasure h hK.measurableSet hk hsurf'
  obtain ⟨l, hl, hjet⟩ := (tendstoInMeasure_of_tendsto_Lp (hp.comp hk'.tendsto_atTop)).exists_seq_tendsto_ae
  have hjetrep : ∀ᵐ x : K ∂jetMeasure K, ∀ j, jetL2 K (s j ∘ X) x = jet (s j ∘ X) x :=
    ae_all_iff.mpr fun j => jetL2_ae fun z hz =>
      ((hs j).comp_contDiffOn h.2.1).contDiffAt (h.1.mem_nhds (hk hz))
  filter_upwards [hparam, hjet, hjetrep] with x hux hpx hrep
  have hvalues : Tendsto (fun j => valueSlot (jetL2 K (s (k (l j)) ∘ X) x))
      atTop (𝓝 (valueSlot (p x))) :=
    (valueSlot.continuous.tendsto (p x)).comp hpx
  have hp' : Tendsto (fun j => s (k (l j)) (X x)) atTop (𝓝 (valueSlot (p x))) :=
    hvalues.congr fun j => by rw [hrep (k (l j)), valueSlot_jet, Function.comp_apply]
  exact tendsto_nhds_unique hp' (hux.comp hl.tendsto_atTop)

/-- Use a smooth family of coordinate jets directly in the local translation criterion. -/
theorem exists_local_smooth_ae_of_contDiffAt_jetTranslationFamily
    (hK : IsCompact K) (hU : IsOpen U) (hUK : U ⊆ K) {x₀ : E n} (hx₀ : x₀ ∈ U)
    {u : E n → ℝ} {F : E n → JetSpace K} (hF : ContDiffAt ℝ ∞ F 0)
    (htrans : ∀ᶠ h in 𝓝 (0 : E n),
      ∀ᵐ x : K ∂jetMeasure K, x.val ∈ U → valueSlot (F h x) = u (x.val + h)) :
    ∃ V : Set (E n), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      ∃ f : E n → ℝ, ContDiff ℝ ∞ f ∧ u =ᵐ[volume.restrict V] f := by
  have hG : ContDiffAt ℝ ∞ (fun h => jetValueL2 K (F h)) 0 :=
    (jetValueL2 K).contDiff.contDiffAt.comp 0 hF
  apply exists_local_smooth_ae_of_contDiffAt_translationFamily hK hU hUK hx₀ hG
  filter_upwards [htrans] with h hh
  exact ((jetValueL2_ae (F h)).and hh).mono fun x hx hxU => hx.1.trans (hx.2 hxU)

end YauGap.Regularity
