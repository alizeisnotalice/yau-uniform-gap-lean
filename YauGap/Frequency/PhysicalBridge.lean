module

public import YauGap.Limit.PhysicalNormalSequence
public import YauGap.Frequency.Selection
public import YauGap.Normalization.Scaling

/-! # One actual physical sequence and the simultaneous area/normal scaling

The chamber representatives are chosen only for the already selected smooth
traces. The ambient surfaces and normal relation are not chosen again. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology ENNReal

namespace YauGap.Frequency

open Normal Resolvent Limit Harmonic Separation Intrinsic Normalization

variable {n : ℕ} {M : Set (E (n+2))}

/-- Build the actual physical sequence from its specified chamber
representatives, retaining all choices pointwise. -/
def physicalSequenceFromExtensions
    (M : ℕ → Set (E (n+2))) (hM : ∀ i, Hypersurface (M i))
    (c : ∀ i : ℕ, Round n → Bool) (hc : ∀ i, GlobalSides (wall (M i)) (c i))
    (a f : ℕ → E (n+2) → ℝ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (A : ∀ i, ActualChamberExtension (hM i) (hc i) (a i) (ha i))
    (B : ∀ i, ActualChamberExtension (hM i) (hc i) (f i) (hf i))
    (κ σ : ℕ → ℝ) (hκ : ∀ i, 0≤κ i) (hσ : ∀ i, 0<σ i)
    (hPair : ∀ i, IsNormalPair (hM i) (surfaceL2 (hM i) (a i) (ha i).continuous)
      ((κ i/σ i) • surfaceL2 (hM i) (f i) (hf i).continuous)) :
    PhysicalNormalSequence n :=
  ⟨M,hM,c,hc,a,f,ha,hf,A,B,κ,σ,hκ,hσ,hPair⟩

/-- All geometric choices are subsequent to the given smooth normal-related
traces. In particular the same surfaces, traces, and scales are used by
each later estimate. -/
def physicalSequenceOfNormal
    (hn : 0<n) (M : ℕ → Set (E (n+2))) (hM : ∀ i, Hypersurface (M i))
    (a f : ℕ → E (n+2) → ℝ)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (κ σ : ℕ → ℝ) (hκ : ∀ i, 0≤κ i) (hσ : ∀ i, 0<σ i)
    (hPair : ∀ i, IsNormalPair (hM i) (surfaceL2 (hM i) (a i) (ha i).continuous)
      ((κ i/σ i) • surfaceL2 (hM i) (f i) (hf i).continuous)) :
    PhysicalNormalSequence n :=
  let c i := Classical.choose (exists_global_sides (hM i) hn)
  let hc i := Classical.choose_spec (exists_global_sides (hM i) hn)
  physicalSequenceFromExtensions M hM c hc a f ha hf
    (fun i => Classical.choice (exists_actualChamberExtension (hM i) (hc i) (ha i)))
    (fun i => Classical.choice (exists_actualChamberExtension (hM i) (hc i) (hf i)))
    κ σ hκ hσ hPair

/-- Actual area factor multiplying the surface Hausdorff measure. -/
def selectedAreaFactor (M : Set (E (n+2))) (a q : ℝ) : ℝ :=
  (a^2/q) / area M

theorem selectedAreaFactor_pos (hM : Hypersurface M) {a q : ℝ}
    (ha : 0<a) (hq : 0<q) :
    0 < selectedAreaFactor M a q := by
  unfold selectedAreaFactor
  have hArea := area_pos hM
  positivity

theorem selectedMeasure_eq_scaled_area (hM : Hypersurface M) {a q : ℝ}
    (hq : 0<q) :
    selectedMeasure (areaProbability M) a q =
      ENNReal.ofReal (selectedAreaFactor M a q) • surfaceMeasure M := by
  unfold selectedMeasure areaProbability selectedAreaFactor
  rw [smul_smul, ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) hq.le),
    div_eq_mul_inv _ (area M)]

/-- The parameter on the unnormalized L² surface graph is the original
probability-normalized parameter times actual surface area. -/
theorem selectedScale_div_areaFactor (hM : Hypersurface M) {s a q : ℝ}
    (ha : 0<a) (hq : 0<q) :
    selectedScale s a q / selectedAreaFactor M a q = s*area M := by
  unfold selectedAreaFactor selectedScale
  field_simp [ha.ne',hq.ne',(area_pos hM).ne']

theorem areaFactor_div_selectedScale (hM : Hypersurface M) {s a q : ℝ}
    (hs : 0<s) (ha : 0<a) (hq : 0<q) :
    selectedAreaFactor M a q / selectedScale s a q = (s*area M)⁻¹ := by
  unfold selectedAreaFactor selectedScale
  field_simp [hs.ne',ha.ne',hq.ne',(area_pos hM).ne']

/-- The unmasked branch uses the same conversion, with no value scaling. -/
theorem unmasked_area_scale (hM : Hypersurface M) {s : ℝ} (hs : 0<s) :
    (area M)⁻¹ / s = (s*area M)⁻¹ := by
  field_simp [hs.ne',(area_pos hM).ne']

/-- A true adjacent full-resolvent pair has the actual normal graph
at the scaled physical charge parameter. -/
theorem adjacent_normal_pair (hM : Hypersurface M) {κ σ : ℝ}
    (hκ : 0<κ) (hσ : 0<σ) (x : ScalarL2 M) :
    IsNormalPair hM (fullP hM (σ/κ) x)
      ((κ/σ) • fullR hM (σ/κ) x) := by
  rw [show fullR hM (σ/κ) x=(σ/κ) • fullFlux hM (σ/κ) x from rfl,
    smul_smul, show κ/σ*(σ/κ)=1 by field_simp [hκ.ne',hσ.ne'], one_smul]
  exact fullP_graph hM (div_pos hσ hκ) x

/-- The same graph identifies the *actual* weak charge, not an independent
surrogate, for the prescribed smooth representatives. -/
theorem adjacent_smooth_normal_pair (hM : Hypersurface M) {κ σ : ℝ}
    (hκ : 0<κ) (hσ : 0<σ) (x : ScalarL2 M)
    {a f : E (n+2) → ℝ} (ha : ContDiff ℝ ∞ a) (hf : ContDiff ℝ ∞ f)
    (hA : surfaceL2 hM a ha.continuous = fullP hM (σ/κ) x)
    (hF : surfaceL2 hM f hf.continuous = fullR hM (σ/κ) x) :
    IsNormalPair hM (surfaceL2 hM a ha.continuous)
      ((κ/σ) • surfaceL2 hM f hf.continuous) := by
  rw [hA,hF]
  exact adjacent_normal_pair hM hκ hσ x

end YauGap.Frequency
