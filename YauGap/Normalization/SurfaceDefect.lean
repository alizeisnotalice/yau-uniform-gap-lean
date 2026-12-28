module

public import YauGap.Normalization.Scaling
public import YauGap.Normalization.MaskMeans
public import YauGap.Normal.ProbabilityJoint
public import YauGap.ChoiWang

/-! # Centered intrinsic defect with exact measure and value scaling -/

@[expose] public noncomputable section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory ENNReal
open MeasureTheory Set

namespace YauGap.Normalization

open Intrinsic

variable {n : ℕ} {M : Set (E (n+2))}

/-- Squared norm of the average as a constant function on the full mass. -/
def meanConstantMass {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : ℝ :=
  (∫ x, f x ∂μ)^2 / μ.real univ

def centeredIntrinsicDefect (M : Set (E (n+2))) (μ : Measure (E (n+2)))
    (ℓ : ℝ) (f : E (n+2) → ℝ) : ℝ :=
  (∫ x, ‖surfaceGradient M f x‖^2 ∂μ) -
    ℓ*((∫ x, (f x)^2 ∂μ) - meanConstantMass μ f)

theorem meanConstantMass_prob {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) :
    meanConstantMass μ f = (∫ x, f x ∂μ)^2 := by
  simp [meanConstantMass,measureReal_def]

theorem centeredIntrinsicDefect_areaProbability (hM : Hypersurface M) (ℓ : ℝ)
    (f : E (n+2) → ℝ) :
    centeredIntrinsicDefect M (areaProbability M) ℓ f =
      (dirichletEnergy M f - ℓ*surfaceMass M f)/area M +
        ℓ*(∫ x, f x ∂areaProbability M)^2 := by
  let : IsProbabilityMeasure (areaProbability M) := Normal.area_probability hM
  rw [centeredIntrinsicDefect, meanConstantMass_prob, integral_areaProbability hM
    (fun x => ‖surfaceGradient M f x‖^2), integral_areaProbability hM (fun x => (f x)^2)]
  change dirichletEnergy M f / area M - ℓ*(surfaceMass M f/area M-_) = _
  ring

theorem centeredIntrinsicDefect_areaProbability_nonneg (hM : Hypersurface M) (hn : 0 < n)
    {f : E (n+2) → ℝ} (hf : ContDiff ℝ ∞ f) :
    0 ≤ centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) f := by
  let τ := areaProbability M
  let c := ∫ x, f x ∂τ
  let g := fun x => f x-c
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hA := area_pos hM
  have hfI := surface_integrable_of_continuousOn hM hf.continuous.continuousOn
  have hf₂I : Integrable (fun x => (f x)^2) (surfaceMeasure M) :=
    surface_integrable_of_continuousOn hM (hf.continuous.pow 2).continuousOn
  have hi : c*area M = ∫ x, f x ∂surfaceMeasure M := by
    dsimp only [c,τ]
    rw [integral_areaProbability hM]
    field_simp
  have hG : (∫ x, g x ∂surfaceMeasure M) = 0 := by
    rw [show g = (fun x => f x-c) from rfl,integral_sub hfI (integrable_const _),integral_const,
      smul_eq_mul,show (surfaceMeasure M).real univ = area M from rfl,mul_comm,hi,sub_self]
  have hEnergy : dirichletEnergy M g = dirichletEnergy M f := by
    unfold dirichletEnergy
    simp only [g,surfaceGradient_sub_const]
  have hMass : surfaceMass M g = surfaceMass M f - c^2*area M := by
    unfold surfaceMass
    rw [show (fun x => (g x)^2) = ((fun x => (f x)^2) - (fun x => (2*c)*f x)) + (fun _ => c^2) by
      funext x; simp only [Pi.add_apply, Pi.sub_apply]; dsimp [g]; ring]
    change (∫ x, (((fun y => (f y)^2) - (fun y => (2*c)*f y)) x + c^2) ∂surfaceMeasure M) = _
    rw [integral_add (hf₂I.sub (hfI.const_mul (2*c))) (integrable_const (c^2))]
    simp only [Pi.sub_apply]
    rw [integral_sub hf₂I (hfI.const_mul (2*c)),integral_const_mul,integral_const,smul_eq_mul,
      show (surfaceMeasure M).real univ = area M from rfl,← hi]
    ring
  have hN := YauGap.centered_defect_nonneg hM hn (hf.sub contDiff_const) hG
  rw [hEnergy,hMass] at hN
  rw [centeredIntrinsicDefect_areaProbability hM]
  change 0 ≤ (dirichletEnergy M f - (n:ℝ)/2*surfaceMass M f)/area M + (n:ℝ)/2*c^2
  exact (div_nonneg hN hA.le).trans_eq (by field_simp [hA.ne']; ring)

theorem weighted_meanConstantMass (hM : Hypersurface M)
    (f : E (n+2) → ℝ) {a q ε : ℝ} (ha : 0 < a) (hq : 0 < q) (hε : ε^2 = 1) :
    let τ := areaProbability M
    let μ := selectedMeasure τ a q
    q * meanConstantMass μ (fun x => (ε/a)*f x) = (∫ x, f x ∂τ)^2 := by
  let τ := areaProbability M
  let : IsProbabilityMeasure τ := Normal.area_probability hM
  change q * meanConstantMass (selectedMeasure τ a q) (fun x => (ε/a)*f x) = _
  rw [meanConstantMass, integral_selectedMeasure τ hq, integral_const_mul,selectedMeasure,
    measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (by positivity)]
  rw [show τ.real univ = 1 by simp [measureReal_def],mul_one]
  simp only [mul_pow,div_pow,hε]
  field_simp [ha.ne',hq.ne']
  rfl

theorem weighted_centeredIntrinsicDefect (hM : Hypersurface M)
    {f : E (n+2) → ℝ} (hf : ContDiff ℝ ∞ f) (ℓ : ℝ)
    {a q ε : ℝ} (ha : 0 < a) (hq : 0 < q) (hε : ε^2 = 1) :
    let τ := areaProbability M
    let μ := selectedMeasure τ a q
    q * centeredIntrinsicDefect M μ ℓ (fun x => (ε/a)*f x) =
      centeredIntrinsicDefect M τ ℓ f := by
  let τ := areaProbability M
  let μ := selectedMeasure τ a q
  let g := fun x => (ε/a)*f x
  let : IsProbabilityMeasure τ := Normal.area_probability hM
  have hmean := weighted_meanConstantMass hM f ha hq hε
  have hm : q*(∫ x, (g x)^2 ∂μ) = ∫ x, (f x)^2 ∂τ := by
    rw [integral_selectedMeasure τ hq]
    have he : (fun x => (g x)^2) = fun x => (ε/a)^2*(f x)^2 := by ext x; simp [g,mul_pow]
    rw [he,integral_const_mul,div_pow,hε]
    field_simp [ha.ne',hq.ne']
  have he : q*(∫ x, ‖surfaceGradient M g x‖^2 ∂μ) =
      ∫ x, ‖surfaceGradient M f x‖^2 ∂τ := by
    rw [integral_selectedMeasure τ hq, integral_areaProbability hM, integral_areaProbability hM]
    change q*(a^2/q*(dirichletEnergy M g/area M)) = dirichletEnergy M f/area M
    rw [dirichletEnergy_mul hM (hf.of_le (by simp)),div_pow,hε]
    field_simp [ha.ne',hq.ne']
  change q * centeredIntrinsicDefect M μ ℓ g = centeredIntrinsicDefect M τ ℓ f
  unfold centeredIntrinsicDefect
  rw [mul_sub,mul_left_comm q ℓ,mul_sub,hm,he,hmean,meanConstantMass_prob]

end YauGap.Normalization
