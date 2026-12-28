module

public import YauGap.Normalization.DefectPair
public import YauGap.Normalization.MaskEnergy

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory ENNReal
open MeasureTheory Set

namespace YauGap.Normalization

open Intrinsic

variable {n : ℕ} {M : Set (E (n+2))}

/-- The zeroth-order centered pairing: the full mass in the average
is essential when the area measure has been renormalized. -/
def centeredAreaMassPair (M : Set (E (n+2))) (f g : E (n+2) → ℝ) : ℝ :=
  surfaceInner M f g / area M -
    (∫ x, f x ∂areaProbability M)*(∫ x, g x ∂areaProbability M)

theorem centeredSurfacePair_eq_massPair (M : Set (E (n+2))) (f g : E (n+2) → ℝ) :
    centeredSurfacePair M f g =
      dirichletForm M f g / area M - ((n:ℝ)/2)*centeredAreaMassPair M f g := by
  unfold centeredSurfacePair centeredAreaMassPair
  ring

theorem centeredIntrinsicDefect_le_energy (hM : Hypersurface M) {f : E (n+2) → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) f ≤ dirichletEnergy M f / area M := by
  let τ := areaProbability M
  let : IsProbabilityMeasure τ := Normal.area_probability hM
  let c := ∫ x, f x ∂τ
  have hfI : Integrable f τ :=
    (surface_integrable_of_continuousOn hM hf.continuous.continuousOn).smul_measure ENNReal.ofReal_ne_top
  have hfI₂ : Integrable (fun x => (f x)^2) τ :=
    (surface_integrable_of_continuousOn hM (hf.continuous.pow 2).continuousOn).smul_measure ENNReal.ofReal_ne_top
  have hnonneg : 0 ≤ (∫ x, (f x-c)^2 ∂τ) := integral_nonneg fun _ => sq_nonneg _
  have hHe : (fun x => (f x-c)^2) = fun x => (f x)^2-(2*c)*f x+c^2 := by funext x; ring
  rw [hHe] at hnonneg
  change 0 ≤ ∫ x, (((fun y => (f y)^2) - (fun y => (2*c)*f y)) x + c^2) ∂τ at hnonneg
  rw [integral_add (hfI₂.sub (hfI.const_mul (2*c))) (integrable_const (c^2))] at hnonneg
  simp only [Pi.sub_apply] at hnonneg
  rw [integral_sub hfI₂ (hfI.const_mul _),integral_const_mul,integral_const,
    show τ.real univ = 1 by simp [measureReal_def],one_smul] at hnonneg
  change 0 ≤ (∫ x, (f x)^2 ∂τ) - (2*c)*c + c^2 at hnonneg
  rw [integral_areaProbability hM] at hnonneg
  rw [centeredIntrinsicDefect_areaProbability hM]
  change (dirichletEnergy M f - (n:ℝ)/2*surfaceMass M f)/area M + (n:ℝ)/2*c^2 ≤ _
  rw [sub_div,mul_div_assoc]
  have hm : c^2 ≤ surfaceMass M f/area M := by
    change 0 ≤ surfaceMass M f/area M - (2*c)*c+c^2 at hnonneg
    linarith
  linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ (n:ℝ)/2 by positivity)]

theorem dirichletForm_comp_eq (M : Set (E (n+2))) {f : E (n+2) → ℝ}
    (hf : ContDiff ℝ ∞ f) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    dirichletForm M f (φ ∘ f) =
      ∫ x, deriv φ (f x) * ‖surfaceGradient M f x‖^2 ∂surfaceMeasure M := by
  unfold dirichletForm
  apply integral_congr_ae
  filter_upwards [] with x
  rw [surfaceGradient_scalar_comp (hf.differentiable (by simp) x)
    ((hφ.differentiable (by simp) (f x)).hasDerivAt),
    real_inner_smul_right,real_inner_self_eq_norm_sq]

theorem dirichletEnergy_comp_le (hM : Hypersurface M) {f : E (n+2) → ℝ}
    (hf : ContDiff ℝ ∞ f) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {K : ℝ} (hk : ∀ y, 0 ≤ deriv φ y ∧ deriv φ y ≤ K) :
    dirichletEnergy M (φ ∘ f) ≤ K * dirichletForm M f (φ ∘ f) := by
  have hA := integrable_surfaceGradient_sq hM ((hφ.comp hf).of_le (by simp))
  have hB := integrable_surfaceGradient_inner hM (hf.of_le (by simp)) ((hφ.comp hf).of_le (by simp))
  unfold dirichletEnergy dirichletForm
  rw [← integral_const_mul]
  apply integral_mono hA (hB.const_mul K)
  intro x
  change ‖surfaceGradient M (φ ∘ f) x‖^2 ≤ K*⟪surfaceGradient M f x,surfaceGradient M (φ ∘ f) x⟫_ℝ
  rw [surfaceGradient_scalar_comp (hf.differentiable (by simp) x)
    ((hφ.differentiable (by simp) (f x)).hasDerivAt),
    real_inner_smul_right,real_inner_self_eq_norm_sq,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (hk (f x)).1,mul_pow]
  nlinarith only [mul_nonneg (mul_nonneg (hk (f x)).1 (sub_nonneg.mpr (hk (f x)).2))
    (sq_nonneg ‖surfaceGradient M f x‖)]

/-- Fixed value-band energy absorption with actual quadratic forms.
The zeroth-order pairing is the explicit tail/constant term, and the
coefficient of the primitive energy is proved by the chain rule. -/
theorem valueBand_absorbed_energy (hM : Hypersurface M) (hn : 0 < n)
    {f : E (n+2) → ℝ} (hf : ContDiff ℝ ∞ f) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {t K A D : ℝ} (ht : 0 < t) (hK : 0 ≤ K) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hφd : ∀ y, 0 ≤ deriv φ y ∧ deriv φ y ≤ K)
    (hZ : t*((n:ℝ)/2)*centeredAreaMassPair M f (φ ∘ f) ≤ A)
    (hDef : t*centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) f ≤ D) :
    t*(dirichletForm M f (φ ∘ f)/area M) ≤ 2*A+D*K := by
  let I := t*(dirichletForm M f (φ ∘ f)/area M)
  let B := t*centeredSurfacePair M f (φ ∘ f)
  let F := t*centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) f
  let G := t*centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) (φ ∘ f)
  have hI : 0 ≤ I := by
    dsimp [I]
    rw [dirichletForm_comp_eq M hf hφ]
    exact mul_nonneg ht.le (div_nonneg (integral_nonneg fun x =>
      mul_nonneg (hφd _).1 (sq_nonneg _)) (area_pos hM).le)
  have hF : 0 ≤ F := mul_nonneg ht.le (centeredIntrinsicDefect_areaProbability_nonneg hM hn hf)
  have hG : 0 ≤ G := mul_nonneg ht.le (centeredIntrinsicDefect_areaProbability_nonneg hM hn (hφ.comp hf))
  have hcs : B^2 ≤ F*G := by
    dsimp [B,F,G]
    rw [mul_pow,show t * centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) f *
      (t * centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) (φ ∘ f)) =
      t^2*(centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) f *
        centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) (φ ∘ f)) by ring]
    exact mul_le_mul_of_nonneg_left (centeredSurfacePair_sq_le hM hn hf (hφ.comp hf)) (sq_nonneg _)
  have hGbd : G ≤ K*I := by
    dsimp [G,I]
    calc
      _ ≤ t*(dirichletEnergy M (φ ∘ f)/area M) := mul_le_mul_of_nonneg_left
        (centeredIntrinsicDefect_le_energy hM (hφ.comp hf)) ht.le
      _ ≤ t*(K * dirichletForm M f (φ ∘ f)/area M) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (dirichletEnergy_comp_le hM hf hφ hφd) (area_pos hM).le) ht.le
      _ = _ := by ring
  have hBbd : B^2 ≤ D*K*I := by
    exact hcs.trans ((mul_le_mul hDef hGbd hG hD).trans_eq (by ring))
  have hmain : I ≤ A+B := by
    dsimp [I,B]
    rw [centeredSurfacePair_eq_massPair]
    linarith only [hZ]
  have hs : 0 ≤ (I-D*K)^2 := sq_nonneg _
  by_contra! hbad
  change 2*A+D*K < I at hbad
  have hP : 0 < I-A := by nlinarith [mul_nonneg hD hK]
  have hAB : (I-A)^2 ≤ B^2 := pow_le_pow_left₀ hP.le (by linarith) 2
  have h' : 0 < (I-A)^2 - D*K*I := by
    have hpos : 0 < I*(I-2*A-D*K) := mul_pos (by nlinarith [mul_nonneg hD hK]) (by linarith)
    nlinarith [sq_nonneg A]
  exact (not_lt_of_ge (hAB.trans hBbd)) (sub_pos.mp h')


/-- The actual restricted surface energy is dominated by the nonnegative
primitive energy, not by the unrestricted energy of the trace. -/
theorem restricted_valueBand_energy_le (hM : Hypersurface M)
    {f : E (n+2) → ℝ} (hf : ContDiff ℝ ∞ f) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {c C : ℝ} (hφp : ∀ y, 0 ≤ deriv φ y)
    (hBand : ∀ y, c ≤ |y| → |y| ≤ C → 1 ≤ deriv φ y) :
    (∫ x in {x | c ≤ |f x| ∧ |f x| ≤ C}, ‖surfaceGradient M f x‖^2 ∂surfaceMeasure M) ≤
      dirichletForm M f (φ ∘ f) := by
  let S := {x | c ≤ |f x| ∧ |f x| ≤ C}
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const hf.continuous.abs.measurable).inter
      (measurableSet_le hf.continuous.abs.measurable measurable_const)
  have hB := integrable_surfaceGradient_inner hM (hf.of_le (by simp)) ((hφ.comp hf).of_le (by simp))
  have hA := (integrable_surfaceGradient_sq hM (hf.of_le (by simp))).indicator hS
  change (∫ x in S, ‖surfaceGradient M f x‖^2 ∂surfaceMeasure M) ≤ _
  rw [← integral_indicator hS]
  unfold dirichletForm
  apply integral_mono hA hB
  intro x
  change S.indicator (fun y => ‖surfaceGradient M f y‖^2) x ≤
    ⟪surfaceGradient M f x,surfaceGradient M (φ ∘ f) x⟫_ℝ
  rw [surfaceGradient_scalar_comp (hf.differentiable (by simp) x)
      ((hφ.differentiable (by simp) (f x)).hasDerivAt),
      real_inner_smul_right,real_inner_self_eq_norm_sq]
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx]
    conv_lhs => rw [← one_mul (‖surfaceGradient M f x‖^2)]
    exact mul_le_mul_of_nonneg_right (hBand (f x) hx.1 hx.2) (sq_nonneg _)
  · rw [indicator_of_notMem hx]
    exact mul_nonneg (hφp _) (sq_nonneg _)

/-- Actual band-energy estimate in an arbitrary positive area renormalization. -/
theorem restricted_valueBand_absorption (hM : Hypersurface M) (hn : 0 < n)
    {f : E (n+2) → ℝ} (hf : ContDiff ℝ ∞ f) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {t K A D c C : ℝ} (ht : 0 < t) (hK : 0 ≤ K) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hφd : ∀ y, 0 ≤ deriv φ y ∧ deriv φ y ≤ K)
    (hBand : ∀ y, c ≤ |y| → |y| ≤ C → 1 ≤ deriv φ y)
    (hZ : t*((n:ℝ)/2)*centeredAreaMassPair M f (φ ∘ f) ≤ A)
    (hDef : t*centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) f ≤ D) :
    t*((∫ x in {x | c ≤ |f x| ∧ |f x| ≤ C}, ‖surfaceGradient M f x‖^2 ∂surfaceMeasure M)/area M) ≤
      2*A+D*K :=
  (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right
      (restricted_valueBand_energy_le hM hf hφ (fun y => (hφd y).1) hBand) (area_pos hM).le)
    ht.le).trans (valueBand_absorbed_energy hM hn hf hφ ht hK hA hD hφd hZ hDef)

end YauGap.Normalization
