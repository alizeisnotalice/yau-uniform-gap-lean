module

public import YauGap.Normalization.SurfaceDefect
public import YauGap.Normalization.SurfaceTransition

/-! # Fixed-width budgets for the concrete intrinsic and normal operators -/

@[expose] public noncomputable section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology ENNReal
open Filter MeasureTheory Set

namespace YauGap.Normalization

open Intrinsic Resolvent

variable {n : ℕ} {M : Set (E (n+2))}

def reflectionMass (hM : Hypersurface M) (s : ℝ) (f : E (n+2) → ℝ)
    (hf : Continuous f) : ℝ :=
  ‖Normal.reflection hM s (surfaceL2 hM f hf)‖^2/area M

theorem reflectionMass_nonneg (hM : Hypersurface M) (s : ℝ)
    {f : E (n+2) → ℝ} (hf : Continuous f) : 0 ≤ reflectionMass hM s f hf :=
  div_nonneg (sq_nonneg _) (area_pos hM).le

theorem sqrt_reflectionMass (hM : Hypersurface M) (s : ℝ)
    {f : E (n+2) → ℝ} (hf : Continuous f) :
    Real.sqrt (reflectionMass hM s f hf) =
      ‖Normal.reflection hM s (surfaceL2 hM f hf)‖/(Real.sqrt (area M)) := by
  rw [reflectionMass,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

theorem reflectionMass_mul (hM : Hypersurface M) (s : ℝ) {f : E (n+2) → ℝ}
    (hf : Continuous f) (c : ℝ) :
    reflectionMass hM s (fun x => c*f x) (continuous_const.mul hf) =
      c^2 * reflectionMass hM s f hf := by
  rw [reflectionMass,reflectionMass,surfaceL2_mul hM hf,map_smul,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,mul_div_assoc]

theorem weighted_reflectionMass (hM : Hypersurface M) (s : ℝ)
    {f : E (n+2) → ℝ} (hf : Continuous f)
    {a q ε : ℝ} (ha : 0 < a) (hq : 0 < q) (hε : ε^2 = 1) :
    q*(selectedMeasure (areaProbability M) a q).real univ *
      reflectionMass hM s (fun x => (ε/a)*f x) (continuous_const.mul hf) =
        reflectionMass hM s f hf := by
  let : IsProbabilityMeasure (areaProbability M) := Normal.area_probability hM
  rw [reflectionMass_mul hM s hf,selectedMeasure,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (by positivity),show (areaProbability M).real univ = 1 by
      simp [measureReal_def],mul_one,div_pow,hε]
  field_simp [ha.ne',hq.ne']

/-- The residual term paired with the square-list multiplier is controlled by
the actual surface residual mass after area normalization. -/
theorem surface_mask_residual_pair_le (hM : Hypersurface M) {u r : E (n+2) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hr : Continuous r)
    (h₂ : (∫ x, (u x)^2 ∂areaProbability M) = 1)
    {L : ℕ} (hL : 0 < L) (F : Finset ℤ) :
    (∫ x, (u x*maskSquareSum L F (u x)) * r x ∂surfaceMeasure M)/area M ≤
      6*(L:ℝ)*Real.sqrt (surfaceMass M r/area M) := by
  obtain ⟨D,hD,hχ⟩ := exists_amplitudeBump_deriv_bound
  let S := fun x => u x*maskSquareSum L F (u x)
  have hS : ContDiff ℝ ∞ S := hu.mul ((maskSquareSum_smooth hL F).comp hu)
  let w := surfaceL2 hM S hS.continuous
  let v := surfaceL2 hM r hr
  have hA := area_pos hM
  have hu₂mass : surfaceMass M u = area M := by
    have he := integral_areaProbability hM (fun x => (u x)^2)
    rw [h₂] at he
    exact ((eq_div_iff hA.ne').mp he).symm.trans (one_mul _)
  have hw : ‖w‖ ≤ 6*(L:ℝ)*Real.sqrt (area M) := by
    have hmass : surfaceMass M S ≤ (6*(L:ℝ))^2 * surfaceMass M u := by
      unfold surfaceMass
      rw [← integral_const_mul]
      have hI : Integrable (fun x => (u x)^2) (surfaceMeasure M) :=
        surface_integrable_of_continuousOn hM (hu.continuous.pow 2).continuousOn
      apply integral_mono (surface_integrable_of_continuousOn hM
        (hS.continuous.pow 2).continuousOn) (hI.const_mul _)
      intro x
      have h₀ : 0 ≤ maskSquareSum L F (u x) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      change (u x*maskSquareSum L F (u x))^2 ≤ (6*(L:ℝ))^2*(u x)^2
      rw [mul_pow,mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀
        (logarithmicMask_square_bounds hL F (u x) hD hχ).1 2) (sq_nonneg _)
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    change ‖surfaceL2 hM S hS.continuous‖^2 ≤ _
    rw [surfaceL2_norm_sq hM hS.continuous,mul_pow,Real.sq_sqrt hA.le]
    rwa [hu₂mass] at hmass
  change surfaceInner M S r/area M ≤ _
  rw [← inner_surfaceL2 hM hS.continuous hr]
  change ⟪w,v⟫_ℝ/area M ≤ _
  refine (div_le_div_of_nonneg_right
    ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))) hA.le).trans_eq ?_
  rw [← surfaceL2_norm_sq hM hr,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  change _ = 6*(L:ℝ)*(‖v‖/Real.sqrt (area M))
  field_simp
  rw [Real.sq_sqrt hA.le]
  ring

/-- The masked defect agrees for signed and absolute values before centering. -/
theorem surface_abs_mask_defect_eq (M : Set (E (n+2))) {u : E (n+2) → ℝ}
    (hu : ContDiff ℝ ∞ u) {L : ℕ} (hL : 0 < L) (j : ℤ) (ℓ : ℝ) :
    let f := fun x => u x*logarithmicMask L j (u x)
    let g := fun x => |u x| * logarithmicMask L j (u x)
    dirichletEnergy M g - ℓ*surfaceMass M g =
      dirichletEnergy M f - ℓ*surfaceMass M f := by
  dsimp only
  simp only [dirichletEnergy, surfaceGradient_abs_mask_norm_eq hu hL j,
    surfaceMass, mul_pow,sq_abs]

def signedMaskTrace (u : E (n+2) → ℝ) (L : ℕ) (j : ℤ) : E (n+2) → ℝ :=
  fun x => u x * logarithmicMask L j (u x)

def absMaskTrace (u : E (n+2) → ℝ) (L : ℕ) (j : ℤ) : E (n+2) → ℝ :=
  fun x => |u x| * logarithmicMask L j (u x)

theorem signedMaskTrace_smooth {u : E (n+2) → ℝ} (hu : ContDiff ℝ ∞ u)
    {L : ℕ} (hL : 0 < L) (j : ℤ) : ContDiff ℝ ∞ (signedMaskTrace u L j) :=
  hu.mul ((logarithmicMask_smooth hL j).comp hu)

theorem absMaskTrace_smooth {u : E (n+2) → ℝ} (hu : ContDiff ℝ ∞ u)
    {L : ℕ} (hL : 0 < L) (j : ℤ) : ContDiff ℝ ∞ (absMaskTrace u L j) :=
  (abs_mask_smooth hL j).comp hu

def surfaceMaskCost (hM : Hypersurface M) (s : ℝ) {u : E (n+2) → ℝ}
    (hu : ContDiff ℝ ∞ u) {L : ℕ} (hL : 0 < L) (j : ℤ) : ℝ :=
  let τ := areaProbability M
  let f := signedMaskTrace u L j
  let g := absMaskTrace u L j
  centeredIntrinsicDefect M τ ((n:ℝ)/2) f + centeredIntrinsicDefect M τ ((n:ℝ)/2) g +
    (meanConstantMass τ f + meanConstantMass τ g) +
      reflectionMass hM s f (signedMaskTrace_smooth hu hL j).continuous

theorem surfaceMaskCost_nonneg (hM : Hypersurface M) (hn : 0 < n) (s : ℝ)
    {u : E (n+2) → ℝ} (hu : ContDiff ℝ ∞ u) {L : ℕ} (hL : 0 < L) (j : ℤ) :
    0 ≤ surfaceMaskCost hM s hu hL j := by
  let : IsProbabilityMeasure (areaProbability M) := Normal.area_probability hM
  unfold surfaceMaskCost
  dsimp only
  rw [meanConstantMass_prob, meanConstantMass_prob]
  have h₁ := centeredIntrinsicDefect_areaProbability_nonneg hM hn (signedMaskTrace_smooth hu hL j)
  have h₂ := centeredIntrinsicDefect_areaProbability_nonneg hM hn (absMaskTrace_smooth hu hL j)
  have h₃ := reflectionMass_nonneg hM s (signedMaskTrace_smooth hu hL j).continuous
  positivity [h₁,h₂,h₃]

theorem sum_surfaceMaskCost_le (hM : Hypersurface M) {s : ℝ} (hs : 0 < s)
    {u r : E (n+2) → ℝ} (hu : ContDiff ℝ ∞ u) (hr : Continuous r)
    (hLap : Green.IsLaplacian M u (fun x => -(r x+(n:ℝ)/2*u x)))
    (h₂ : (∫ x, (u x)^2 ∂areaProbability M) = 1)
    {L : ℕ} (hL : 0 < L) (F : Finset ℤ) {D : ℝ} (hD : 0 ≤ D)
    (hχ : ∀ y, |deriv amplitudeBump y| ≤ D) :
    let ℓ := (n:ℝ)/2
    let K := (6*D^2/(Real.log 2)^2)/(L:ℝ)
    (∑ j ∈ F, surfaceMaskCost hM s hu hL j) ≤
      12*(L:ℝ)*Real.sqrt (surfaceMass M r/area M) +
      (2*(dirichletEnergy M u/area M)+16)*K +
      (ℓ+1)*(12*(L:ℝ)*(∫ x, |u x| ∂areaProbability M)^2) +
      6*(L:ℝ)*Real.sqrt (reflectionMass hM s u hu.continuous) := by
  let τ := areaProbability M
  let ℓ := (n:ℝ)/2
  let K := (6*D^2/(Real.log 2)^2)/(L:ℝ)
  let f := signedMaskTrace u L
  let g := absMaskTrace u L
  let : IsProbabilityMeasure τ := Normal.area_probability hM
  let E₀ := dirichletEnergy M u/area M
  let d := Real.sqrt (surfaceMass M r/area M)
  let z := Real.sqrt (reflectionMass hM s u hu.continuous)
  let c := ∫ x, |u x| ∂τ
  let m₁ := ∑ j ∈ F, (∫ x, f j x ∂τ)^2
  let m₂ := ∑ j ∈ F, (∫ x, g j x ∂τ)^2
  let A := ∑ j ∈ F, (dirichletEnergy M (f j)-ℓ*surfaceMass M (f j))/area M
  let R := ∑ j ∈ F, reflectionMass hM s (f j) (signedMaskTrace_smooth hu hL j).continuous
  have hApos := area_pos hM
  have hI : Integrable (fun x => |u x|) τ :=
    (surface_integrable_of_continuousOn hM hu.continuous.abs.continuousOn).smul_measure
      ENNReal.ofReal_ne_top
  have hμ₁ : m₁ ≤ 6*(L:ℝ)*c^2 :=
    mask_means_square_le τ hu.continuous.measurable hu.continuous.measurable hI
      (fun _ => le_rfl) hL F
  have hμ₂ : m₂ ≤ 6*(L:ℝ)*c^2 :=
    mask_means_square_le τ hu.continuous.measurable hu.continuous.abs.measurable hI
      (fun x => by rw [abs_abs]) hL F
  have hR : R ≤ 6*(L:ℝ)*z+16*K := by
    rw [show z = _ from sqrt_reflectionMass hM s hu.continuous]
    exact surface_reflection_mask_bound hM hs hu h₂ hL F hD hχ
  have hA : A ≤ 6*(L:ℝ)*d+K*E₀ := by
    unfold A
    rw [← Finset.sum_div]
    have h₀ := surface_mask_defect_le hM hu hr.continuousOn ℓ hLap hL F hD hχ
    change (∑ j ∈ F, (dirichletEnergy M (f j)-ℓ*surfaceMass M (f j))) ≤
      (∫ x, (u x*maskSquareSum L F (u x))*r x ∂surfaceMeasure M) +
        K*dirichletEnergy M u at h₀
    refine (div_le_div_of_nonneg_right h₀ hApos.le).trans ?_
    rw [add_div,mul_div_assoc]
    exact add_le_add_left (surface_mask_residual_pair_le hM hu hr h₂ hL F) _
  have hcost : (∑ j ∈ F, surfaceMaskCost hM s hu hL j) =
      2*A + (ℓ+1)*(m₁+m₂)+R := by
    unfold surfaceMaskCost
    simp only [centeredIntrinsicDefect_areaProbability hM, meanConstantMass_prob]
    have hAbs (j : ℤ) : dirichletEnergy M (g j) - ℓ*surfaceMass M (g j) =
        dirichletEnergy M (f j) - ℓ*surfaceMass M (f j) := surface_abs_mask_defect_eq M hu hL j ℓ
    change (∑ j ∈ F,
      (((dirichletEnergy M (f j)-ℓ*surfaceMass M (f j))/area M + ℓ*(∫ x, f j x ∂τ)^2) +
      ((dirichletEnergy M (g j)-ℓ*surfaceMass M (g j))/area M + ℓ*(∫ x, g j x ∂τ)^2) +
      ((∫ x, f j x ∂τ)^2 + (∫ x, g j x ∂τ)^2) +
      reflectionMass hM s (f j) (signedMaskTrace_smooth hu hL j).continuous)) = _
    simp only [hAbs,Finset.sum_add_distrib,← Finset.mul_sum]
    change A+ℓ*m₁+(A+ℓ*m₂)+(m₁+m₂)+R = _
    ring
  change _ ≤ 12*(L:ℝ)*d+(2*E₀+16)*K+(ℓ+1)*(12*(L:ℝ)*c^2)+6*(L:ℝ)*z
  rw [hcost]
  have hmean := mul_le_mul_of_nonneg_left (add_le_add hμ₁ hμ₂)
    (show 0 ≤ ℓ+1 by dsimp [ℓ]; positivity)
  linarith only [hA,hmean,hR]

end YauGap.Normalization
