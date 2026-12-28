module

public import YauGap.Harmonic.NormalEquation
public import YauGap.Regularity.Variations
public import YauGap.Green.Localization

/-! # The harmonic equation for a strong jet limit in coordinates -/

@[expose] public noncomputable section

open scoped BigOperators ContDiff Distributions MeasureTheory Topology
open Filter Function MeasureTheory Set TopologicalSpace

namespace YauGap.Limit

open Geometry Regularity Extension Harmonic

variable {n : ℕ} {M : Set (E (n+2))} {U K : Set (E n)} {W : Opens (E n)}
    {X : E n → E (n+2)} [CompactSpace K]

theorem weakHelmholtz_distribution_divergence (hX : Patch M U X) (hk : K ⊆ U)
    (hW : (W : Set (E n)) ⊆ interior K)
    {s : ℕ → E n → ℝ} (hs : ∀ j x, x ∈ K → ContDiffAt ℝ ∞ (s j) x)
    {p : JetSpace K} (hp : Tendsto (fun j => jetL2 K (s j)) atTop (𝓝 p))
     {lam:ℝ} (hweak : ∀ z : variations K, helmholtz K X lam p z.val = 0)
    (a : Fin n → Fin n → E n → ℝ) (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (heq : ∀ i j, EqOn (a i j) (leading X i j) W)
    (d:E n→ℝ)(hd:ContDiff ℝ ∞ d)(hde:EqOn d (zeroth X lam) W) :
    (∑ i : Fin n, ∑ j : Fin n, distributionDerivative (coordinateVector i)
      (distributionMultiply (a i j) (distributionDerivative (coordinateVector j)
        (jetDistribution (W := W) valueSlot p)))) + distributionMultiply d (jetDistribution (W:=W) valueSlot p) = 0 := by
  ext φ
  let q := jetL2 K φ
  have hφ : ContDiff ℝ ∞ (φ : E n → ℝ) := φ.contDiff
  have hq : q ∈ variations K := smooth_mem_variations hφ (φ.tsupport_subset.trans hW)
  have hB := hweak ⟨q,hq⟩
  have hb (i j : Fin n) : ContinuousOn (leading X i j) K := fun x hx =>
    (smooth_leading hX (hk hx) i j).continuousAt.continuousWithinAt
  let A (i j : Fin n) :=
    integratedForm (jetMeasure K) (derivativeSlot j) (derivativeSlot i) (restrictC K (leading X i j))
  let Z:=integratedForm (jetMeasure K) (valueSlot (n:=n)) valueSlot (restrictC K (zeroth X lam))
  change ((∑ i, ∑ j, A i j) - Z) p q = 0 at hB
  simp only [_root_.sub_apply, _root_.sum_apply] at hB
  have hSum:(∑ i,∑ j,A i j p q)=Z p q:=sub_eq_zero.mp hB
  have hZ:distributionMultiply d (jetDistribution (W:=W) valueSlot p) φ=Z p q:=by
    rw [Distribution.smulLeftCLM_apply_apply,jetDistribution_apply,jetTestPairing_apply]
    unfold Z
    rw [integratedForm_apply]
    apply integral_congr_ae
    filter_upwards [jetL2_ae (K:=K) (fun x _=>hφ.contDiffAt)] with x hqx
    change restrictC K (TestFunction.smulLeftCLM W ℝ ⊤ d φ) x * valueSlot (p x) =
      restrictC K (zeroth X lam) x * valueSlot (p x) * valueSlot (q x)
    have hCont:ContinuousOn (zeroth X lam) K:=fun x hx=>
      (smooth_zeroth hX (hk hx) lam).continuousAt.continuousWithinAt
    rw[restrictC,ContinuousMap.mkD_apply_of_continuousOn
      (TestFunction.contDiff _).continuous.continuousOn,TestFunction.smulLeftCLM_apply_apply hd,
      restrictC,ContinuousMap.mkD_apply_of_continuousOn hCont]
    change q x=jet φ x.val at hqx
    rw[hqx, valueSlot_jet]
    by_cases h:x.val∈W
    · rw[hde h];ring
    · have hz:φ x.val=0:=image_eq_zero_of_notMem_tsupport (fun H=>h (φ.tsupport_subset H))
      simp[hz]
  have hpair (i j : Fin n) :
      distributionDerivative (coordinateVector i)
        (distributionMultiply (a i j) (distributionDerivative (coordinateVector j)
          (jetDistribution (W := W) valueSlot p))) φ = -(A i j p q) := by
    let ψ := testDerivative (coordinateVector i) φ
    rw [distributionDerivative_jetDistribution (hW.trans interior_subset) hs hp,
      Distribution.lineDerivCLM_apply, Distribution.smulLeftCLM_apply_apply,
      jetDistribution_apply, jetTestPairing_apply]
    unfold A
    rw [integratedForm_apply]
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [jetL2_ae (K := K) (fun x _ => hφ.contDiffAt)] with x hqx
    change restrictC K (TestFunction.smulLeftCLM W ℝ ⊤ (a i j) ψ) x * derivativeSlot j (p x) =
      restrictC K (leading X i j) x * derivativeSlot j (p x) * derivativeSlot i (q x)
    rw [restrictC, ContinuousMap.mkD_apply_of_continuousOn
      (TestFunction.contDiff _).continuous.continuousOn, TestFunction.smulLeftCLM_apply_apply (ha i j),
      restrictC, ContinuousMap.mkD_apply_of_continuousOn (hb i j)]
    change q x = jet φ x.val at hqx
    rw [hqx, derivativeSlot_jet, ← show (ψ x.val) = fderiv ℝ φ x.val (coordinateVector i) from
      testDerivative_apply (coordinateVector i) φ x.val]
    by_cases hxW : x.val ∈ W
    · rw [heq i j hxW]
      ring
    · have h0 : ψ x.val = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hxW (ψ.tsupport_subset h))
      simp [h0]
  simp only [_root_.add_apply, _root_.sum_apply, _root_.zero_apply, hpair, Finset.sum_neg_distrib,hZ,hSum,neg_add_cancel]

end YauGap.Limit
