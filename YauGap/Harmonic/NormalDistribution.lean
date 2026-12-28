module

public import YauGap.Geometry.ReillyBochner
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public noncomputable section

open scoped ContDiff Distributions MeasureTheory
open Filter MeasureTheory Set TopologicalSpace

namespace YauGap.Harmonic

open Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Opens E}

abbrev ScalarDistribution (U : Opens E) := 𝓓'(U, ℝ)

abbrev distributionDerivative (v : E) : ScalarDistribution U →L[ℝ] ScalarDistribution U :=
  Distribution.lineDerivCLM v

abbrev distributionMultiply (a : E → ℝ) : ScalarDistribution U →L[ℝ] ScalarDistribution U :=
  Distribution.smulLeftCLM U ℝ ⊤ a

abbrev testDerivative (v : E) : 𝓓(U, ℝ) →L[ℝ] 𝓓(U, ℝ) :=
  TestFunction.lineDerivCLM ℝ v

theorem testDerivative_apply (v : E) (φ : 𝓓(U, ℝ)) (x : E) :
    testDerivative v φ x = directionalDerivative φ v x := by
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
    (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]
  rfl

theorem continuousDiff_directionalDerivative {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (v : E) :
    ContDiff ℝ ∞ (directionalDerivative a v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (ha.fderiv_right (by simp))

variable [FiniteDimensional ℝ E]

/-- Commutation of fixed-direction distributional derivatives. -/
theorem distributionDerivative_comm (v w : E) (T : ScalarDistribution U) :
    distributionDerivative v (distributionDerivative w T) =
      distributionDerivative w (distributionDerivative v T) := by
  have htest (φ : 𝓓(U, ℝ)) : testDerivative v (testDerivative w φ) = testDerivative w (testDerivative v φ) := by
    ext x
    have hv : (testDerivative v φ : E → ℝ) = directionalDerivative φ v :=
      funext (testDerivative_apply v φ)
    have hw : (testDerivative w φ : E → ℝ) = directionalDerivative φ w :=
      funext (testDerivative_apply w φ)
    rw [testDerivative_apply, testDerivative_apply, hw, hv]
    exact directionalDerivative_comm (φ.contDiff.contDiffAt.of_le (by simp)) v w
  ext φ
  simp only [distributionDerivative, Distribution.lineDerivCLM_apply, neg_neg]
  rw [htest]

/-- Leibniz's rule for a scalar distribution and a smooth coefficient. -/
theorem distributionDerivative_multiply (v : E) {a : E → ℝ} (ha : ContDiff ℝ ∞ a)
    (T : ScalarDistribution U) :
    distributionDerivative v (distributionMultiply a T) =
      distributionMultiply a (distributionDerivative v T) + distributionMultiply (directionalDerivative a v) T := by
  let mult (a : E → ℝ) : 𝓓(U, ℝ) →L[ℝ] 𝓓(U, ℝ) := TestFunction.smulLeftCLM U ℝ ⊤ a
  have hd := continuousDiff_directionalDerivative ha v
  have ht (φ : 𝓓(U, ℝ)) : testDerivative v (mult a φ) =
      mult a (testDerivative v φ) + mult (directionalDerivative a v) φ := by
    ext x
    have hm : (mult a φ : E → ℝ) = a * φ := funext fun y => by
      simpa only [mult, smul_eq_mul, Pi.mul_apply] using (TestFunction.smulLeftCLM_apply_apply ha φ y)
    change testDerivative v (mult a φ) x = mult a (testDerivative v φ) x + mult (directionalDerivative a v) φ x
    rw [testDerivative_apply, hm]
    rw [show mult a (testDerivative v φ) x = a x * testDerivative v φ x from
      TestFunction.smulLeftCLM_apply_apply ha _ _,
      show mult (directionalDerivative a v) φ x = directionalDerivative a v x * φ x from
      TestFunction.smulLeftCLM_apply_apply hd _ _, testDerivative_apply]
    have h := ((ha.differentiable (by simp) x).hasFDerivAt.mul
      ((φ.contDiff.differentiable (by simp) x).hasFDerivAt)).fderiv
    unfold directionalDerivative
    rw [h, _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm (φ x)]
  ext φ
  change -T (mult a (testDerivative v φ)) = -T (testDerivative v (mult a φ)) +
    T (mult (directionalDerivative a v) φ)
  rw [ht, map_add]
  abel

section L2

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]

/-- A distribution is represented by a function square-integrable on the open set. -/
def DistributionL2 (μ : Measure E) (T : ScalarDistribution U) : Prop :=
  ∃ f : E → ℝ, MemLp f 2 (μ.restrict U) ∧ T = Distribution.ofFun U f μ ⊤

private theorem locallyIntegrableOn_of_memLp_two {f : E → ℝ} (hf : MemLp f 2 (μ.restrict U)) :
    LocallyIntegrableOn f U μ :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable (by norm_num))

theorem distributionL2_zero : DistributionL2 μ (0 : ScalarDistribution U) :=
  ⟨0, MemLp.zero, Distribution.ofFun_zero.symm⟩

theorem DistributionL2.add {T S : ScalarDistribution U} (hT : DistributionL2 μ T)
    (hS : DistributionL2 μ S) : DistributionL2 μ (T + S) := by
  obtain ⟨f, hf, rfl⟩ := hT
  obtain ⟨g, hg, rfl⟩ := hS
  exact ⟨f + g, hf.add hg, (Distribution.ofFun_add (locallyIntegrableOn_of_memLp_two hf)
    (locallyIntegrableOn_of_memLp_two hg)).symm⟩

theorem DistributionL2.multiply {T : ScalarDistribution U} (hT : DistributionL2 μ T)
    (hU : IsCompact (closure (U : Set E))) {a : E → ℝ} (ha : ContDiff ℝ ∞ a) :
    DistributionL2 μ (distributionMultiply a T) := by
  obtain ⟨f, hf, rfl⟩ := hT
  obtain ⟨C, hC⟩ := (hU.image ha.continuous.norm).bddAbove
  have hbound : ∀ᵐ x ∂μ.restrict U, ‖a x‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := μ) U.isOpen.measurableSet] with x hx
    exact hC ⟨x, subset_closure hx, rfl⟩
  have haLp := memLp_top_of_bound ha.continuous.aestronglyMeasurable C hbound
  exact ⟨fun x => a x • f x, haLp.smul hf,
    Distribution.smulLeftCLM_ofFun ha (locallyIntegrableOn_of_memLp_two hf)⟩

end L2
end YauGap.Harmonic
