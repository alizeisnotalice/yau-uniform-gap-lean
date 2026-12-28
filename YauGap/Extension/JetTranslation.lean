module

public import YauGap.Regularity.Identify
public import YauGap.Regularity.Shift
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # Translation of a strong jet limit on the plateau of a shift -/

@[expose] public noncomputable section

open MeasureTheory Filter Function Set
open scoped ContDiff Topology

namespace YauGap.Extension

open Regularity

variable {n : ℕ} {K V : Set (E n)} {η : E n → ℝ} {h x : E n}

open Classical in
/-- The zero extension is used only to state translations without dependent arguments. -/
def jetRep (p : JetSpace K) (y : E n) : Jet n :=
  if hy : y ∈ K then p ⟨y,hy⟩ else 0

@[simp] theorem jetRep_coe (p : JetSpace K) (y : K) : jetRep p y.val = p y := by
  simp [jetRep, y.property]

theorem jet_translate (g : E n → ℝ) (h : E n) (hη : ∀ᶠ y in 𝓝 x, η y = 1) :
    jet (g ∘ shift η h) x = jet g (x+h) := by
  have he : g ∘ shift η h =ᶠ[𝓝 x] fun y => g (y+h) := by
    filter_upwards [hη] with y hy
    simp only [comp_apply, shift, hy, one_smul]
  unfold jet gradient
  rw [he.eq_of_nhds, he.fderiv_eq, fderiv_comp_add_right]

variable [CompactSpace K] {s : ℕ → E n → ℝ} {p q : JetSpace K}

theorem exists_ae_jet_subsequence (hs : ∀ j, ∀ x ∈ K, ContDiffAt ℝ ∞ (s j) x)
    (hp : Tendsto (fun j => jetL2 K (s j)) atTop (𝓝 p)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ y ∂volume.restrict K,
      Tendsto (fun j => jet (s (k j)) y) atTop (𝓝 (jetRep p y)) := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨k, hk, ht⟩ := (tendstoInMeasure_of_tendsto_Lp hp).exists_seq_tendsto_ae
  have he : ∀ᵐ y : K ∂jetMeasure K, ∀ j, jetL2 K (s j) y = jet (s j) y :=
    ae_all_iff.mpr fun j => jetL2_ae (hs j)
  refine ⟨k, hk, (ae_restrict_iff_subtype hK.measurableSet).2 ?_⟩
  filter_upwards [ht, he] with y hy hy'
  rw [jetRep_coe]
  exact hy.congr (fun j => hy' (k j))

theorem jet_motion_eq (hs : ∀ j, ∀ x ∈ K, ContDiffAt ℝ ∞ (s j) x)
    (hs' : ∀ j, ∀ x ∈ K, ContDiffAt ℝ ∞ (s j ∘ shift η h) x)
    (hp : Tendsto (fun j => jetL2 K (s j)) atTop (𝓝 p))
    (hq : Tendsto (fun j => jetL2 K (s j ∘ shift η h)) atTop (𝓝 q))
    (hV : IsOpen V) (hη : ∀ x ∈ V, η x = 1) (hm : MapsTo (shift η h) K K) :
    ∀ᵐ y : K ∂jetMeasure K, y.val ∈ V → q y = jetRep p (y.val + h) := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨k, hk, ht⟩ := exists_ae_jet_subsequence hs hp
  obtain ⟨l, hl, hu⟩ := exists_ae_jet_subsequence
    (s := fun j => s (k j) ∘ shift η h) (fun j => hs' (k j)) (hq.comp hk.tendsto_atTop)
  have ht' := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae
    ((ae_restrict_iff' hK.measurableSet).mp ht)
  have ht'' := (ae_restrict_iff_subtype hK.measurableSet).mp
    (ht'.filter_mono (ae_mono Measure.restrict_le_self))
  filter_upwards [ht'', (ae_restrict_iff_subtype hK.measurableSet).mp hu] with y hy hy' hyv
  have he : ∀ᶠ z in 𝓝 y.val, η z = 1 := (hV.eventually_mem hyv).mono hη
  have hm' := hm y.property
  rw [shift, hη y.val hyv, one_smul] at hm'
  rw [jetRep_coe] at hy'
  apply tendsto_nhds_unique hy'
  exact ((hy hm').comp hl.tendsto_atTop).congr fun j => (jet_translate (s (k (l j))) h he).symm

end YauGap.Extension
