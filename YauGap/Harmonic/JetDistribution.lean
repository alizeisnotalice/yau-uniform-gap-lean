module

public import YauGap.Harmonic.NormalDistribution
public import YauGap.Extension.JetTranslation
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Distributions associated with limits of Euclidean jets -/

@[expose] public noncomputable section

open scoped ContDiff Distributions MeasureTheory Topology
open Filter Function MeasureTheory Set TopologicalSpace

namespace YauGap.Harmonic

open Geometry Regularity Extension

variable {n : ℕ} {K : Set (E n)} {W : Opens (E n)}

theorem memLp_jetRep (hK : MeasurableSet K) (p : JetSpace K) :
    MemLp (jetRep p) 2 (volume : Measure (E n)) := by
  have hind : K.indicator (jetRep p) = jetRep p := by
    funext x
    by_cases hx : x ∈ K <;> simp [jetRep, hx]
  rw [← hind, memLp_indicator_iff_restrict hK.nullMeasurableSet,
    ← hK.map_subtypeVal_volume, (MeasurableEmbedding.subtypeVal hK).memLp_map_measure_iff,
    volume_set_subtypeVal_def]
  change MemLp (jetRep p ∘ Subtype.val) 2 (jetMeasure K)
  simpa only [Function.comp_def, jetRep_coe] using Lp.memLp p

/-- The distribution represented by a scalar component of a square-integrable jet. -/
def jetDistribution (L : Jet n →L[ℝ] ℝ) (p : JetSpace K) : ScalarDistribution W :=
  Distribution.ofFun W (L ∘ jetRep p) volume ⊤

theorem distributionL2_jetDistribution (hK : MeasurableSet K)
    (L : Jet n →L[ℝ] ℝ) (p : JetSpace K) :
    DistributionL2 volume (jetDistribution (W := W) L p) :=
  ⟨L ∘ jetRep p, (L.comp_memLp' (memLp_jetRep hK p)).mono_measure Measure.restrict_le_self, rfl⟩

variable [CompactSpace K]

/-- Integration of a scalar jet component against a continuous parameter function. -/
def jetTestPairing (L : Jet n →L[ℝ] ℝ) (b : C(K, ℝ)) : JetSpace K →L[ℝ] ℝ :=
  (scaleComponent L).lpPairing (jetMeasure K) 2 2 (ContinuousMap.toLp 2 (jetMeasure K) ℝ b)

theorem jetTestPairing_apply (L : Jet n →L[ℝ] ℝ) (b : C(K, ℝ)) (p : JetSpace K) :
    jetTestPairing L b p = ∫ x : K, b x * L (p x) ∂jetMeasure K := by
  unfold jetTestPairing
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (jetMeasure K) b] with x hx
  change ContinuousMap.toLp 2 (jetMeasure K) ℝ b x * L (p x) = b x * L (p x)
  rw [hx]

theorem jetTestPairing_integral (L : Jet n →L[ℝ] ℝ) {b : E n → ℝ} (hb : ContinuousOn b K)
    (p : JetSpace K) :
    jetTestPairing L (restrictC K b) p = ∫ x, b x * L (jetRep p x) := by
  rw [jetTestPairing_apply, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := K) (fun x hx => by simp [jetRep, hx]), ← integral_jetMeasure K]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [jetRep_coe, restrictC, ContinuousMap.mkD_apply_of_continuousOn hb]

theorem jetDistribution_apply (L : Jet n →L[ℝ] ℝ) (p : JetSpace K)
    (φ : 𝓓(W, ℝ)) :
    jetDistribution L p φ = jetTestPairing L (restrictC K φ) p := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hloc := (L.comp_memLp' (memLp_jetRep hK.measurableSet p)).locallyIntegrable (by norm_num)
  rw [jetDistribution, Distribution.ofFun_apply (hloc.locallyIntegrableOn W),
    jetTestPairing_integral L φ.contDiff.continuous.continuousOn]
  rfl

private theorem jetTestPairing_jetL2 (L : Jet n →L[ℝ] ℝ) {s b : E n → ℝ}
    (hs : ∀ x ∈ K, ContDiffAt ℝ ∞ s x) (hb : ContinuousOn b K) (hbK : tsupport b ⊆ K) :
    jetTestPairing L (restrictC K b) (jetL2 K s) = ∫ x, b x * L (jet s x) := by
  rw [jetTestPairing_apply, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := K) (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hbK h)), zero_mul]),
    ← integral_jetMeasure K]
  apply integral_congr_ae
  filter_upwards [jetL2_ae hs] with x hx
  rw [hx, restrictC, ContinuousMap.mkD_apply_of_continuousOn hb]

/-- A strong jet limit carries the actual distributional derivative in its gradient slot. -/
theorem distributionDerivative_jetDistribution (hW : (W : Set (E n)) ⊆ K)
    {s : ℕ → E n → ℝ} (hs : ∀ j x, x ∈ K → ContDiffAt ℝ ∞ (s j) x)
    {p : JetSpace K} (hp : Tendsto (fun j => jetL2 K (s j)) atTop (𝓝 p)) (i : Fin n) :
    distributionDerivative (coordinateVector i) (jetDistribution (W := W) valueSlot p) =
      jetDistribution (derivativeSlot i) p := by
  let v := coordinateVector i
  ext φ
  let ψ : 𝓓(W, ℝ) := TestFunction.lineDerivCLM ℝ v φ
  have hψ : (ψ : E n → ℝ) = fun x => fderiv ℝ φ x v := by
    funext x
    exact testDerivative_apply v φ x
  change -jetDistribution valueSlot p ψ = jetDistribution (derivativeSlot i) p φ
  rw [jetDistribution_apply, jetDistribution_apply]
  have hL := ((jetTestPairing valueSlot (restrictC K ψ)).continuous.tendsto p).comp hp |>.neg
  have hR := ((jetTestPairing (derivativeSlot i) (restrictC K φ)).continuous.tendsto p).comp hp
  apply tendsto_nhds_unique hL
  apply hR.congr
  intro j
  rw [comp_apply, comp_apply,
    jetTestPairing_jetL2 _ (hs j) φ.contDiff.continuous.continuousOn (φ.tsupport_subset.trans hW),
    jetTestPairing_jetL2 _ (hs j) ψ.contDiff.continuous.continuousOn (ψ.tsupport_subset.trans hW)]
  simp only [valueSlot_jet, derivativeSlot_jet, hψ]
  have hf (x : E n) (hx : x ∈ tsupport φ) : ContDiffAt ℝ ∞ (s j) x :=
    hs j x (hW (φ.tsupport_subset hx))
  have hdf : ContinuousOn (fun x => fderiv ℝ (s j) x v) (tsupport φ) := fun x hx =>
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.comp
      ((hf x hx).fderiv_right (m := 0) (by simp)).continuousAt).continuousWithinAt
  have hcf : ContinuousOn (s j) (tsupport φ) := fun x hx =>
    (hf x hx).continuousAt.continuousWithinAt
  have hφ0 (x : E n) (hx : x ∉ tsupport φ) : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hψ0 (x : E n) (hx : x ∉ tsupport φ) : fderiv ℝ φ x v = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ hx, _root_.zero_apply]
  have h1 : Integrable (fun x => fderiv ℝ (s j) x v * φ x) :=
    ((hdf.mul φ.contDiff.continuous.continuousOn).integrableOn_compact φ.hasCompactSupport)
      |>.integrable_of_forall_notMem_eq_zero (fun x hx => by simp [Pi.mul_apply, hφ0 x hx])
  have h2 : Integrable (fun x => s j x * fderiv ℝ φ x v) :=
    ((hcf.mul (hψ ▸ ψ.contDiff.continuous.continuousOn)).integrableOn_compact φ.hasCompactSupport)
      |>.integrable_of_forall_notMem_eq_zero (fun x hx => by simp [Pi.mul_apply, hψ0 x hx])
  have h3 : Integrable (fun x => s j x * φ x) :=
    ((hcf.mul φ.contDiff.continuous.continuousOn).integrableOn_compact φ.hasCompactSupport)
      |>.integrable_of_forall_notMem_eq_zero (fun x hx => by simp [Pi.mul_apply, hφ0 x hx])
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (fun x hx => (hf x hx).differentiableAt (by simp)) (fun x _ => φ.contDiff.differentiable (by simp) x)
  simpa only [mul_comm (φ _), mul_comm (fderiv ℝ φ _ v), neg_neg, v] using (congrArg Neg.neg h).symm

end YauGap.Harmonic
