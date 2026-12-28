module

public import YauGap.Frequency.Selection
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The finite-prefix issue in the frequency selection statement -/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace YauGap.Frequency

variable {n : ℕ}

theorem band_eq_zero_of_first_above {M : Set (E (n+2))} {l b : ℝ}
    (hl : IsLeast (positiveSpectrum M) l) (hb : b < l)
    {u : E (n+2) → ℝ} (hu : InBand M b u) : EqOn u 0 M := by
  let Z : Submodule ℝ (E (n+2) → ℝ) := {
    carrier := {f | ∀ x ∈ M, f x = 0}
    zero_mem' := fun _ _ => rfl
    add_mem' := by intro a b ha hb x hx; change a x + b x = 0; rw [ha x hx,hb x hx,add_zero]
    smul_mem' := by intro a f hf x hx; change a * f x = 0; rw [hf x hx,mul_zero] }
  have hspan : Submodule.span ℝ {f : E (n+2) → ℝ | ContDiff ℝ ∞ f ∧
      ∃ l ∈ Ioc (0 : ℝ) b, Laplacian M f (fun x => -(l * f x))} ≤ Z := by
    apply Submodule.span_le.mpr
    rintro f ⟨hf,a,ha,hΔ⟩ x hx
    by_contra hn
    have he := Green.mem_of_eigenfunction ha.1 hf ⟨x,hx,hn⟩ (laplacian_iff.mp hΔ)
    exact (not_lt_of_ge (hl.2 he)) (ha.2.trans_lt hb)
  obtain ⟨w,hw,hwu⟩ := hu
  have hw' : w ∈ Z := hspan hw
  intro x hx
  exact (hwu hx).symm.trans (hw' x hx)

theorem band_probability_zero_of_first_above {M : Set (E (n+2))} (hM : Hypersurface M)
    {l b : ℝ} (hl : IsLeast (positiveSpectrum M) l) (hb : b < l)
    {u : E (n+2) → ℝ} (hu : InBand M b u) : (∫x,(u x)^2 ∂probability M) = 0 := by
  have hz := band_eq_zero_of_first_above hl hb hu
  change (∫x,(u x)^2 ∂Intrinsic.areaProbability M) = 0
  rw [Intrinsic.integral_areaProbability hM]
  have he : ∀ᵐ x ∂surfaceMeasure M, (u x)^2 = 0 := by
    have hAE : ∀ᵐ x ∂surfaceMeasure M, x ∈ M := ae_restrict_mem hM.1.measurableSet
    filter_upwards [hAE] with x hx
    rw [show u x = 0 from hz hx]
    norm_num
  rw [integral_congr_ae he,integral_zero,zero_div]

theorem not_selected_of_first_above (M : ℕ → Set (E (n+2))) (i : ℕ)
    (hM : Hypersurface (M i)) {l : ℝ} (hl : IsLeast (positiveSpectrum (M i)) l)
    (hb : 3*(n:ℝ)/4 < l) : ¬ Selected M := by
  rintro ⟨s,u,v,z,hD,h₁,h₂,h₃⟩
  obtain ⟨hs,hu,hv,hz,hm,hMass,hBand,hLap,hRobin⟩ := hD i
  exact zero_ne_one ((band_probability_zero_of_first_above hM hl hb hBand).symm.trans hMass)

/-- A genuine counterexample to universal no-tail selection would follow
from any approaching sequence and one surface whose first eigenvalue lies
above the cutoff. In the contradiction setup this exposes the unjustified
finite-prefix normalization without presupposing the uniform gap theorem. -/
theorem prefix_obstruction (happroach : ApproachesThreshold n)
    {M₀ : Set (E (n+2))} (hM₀ : Hypersurface M₀) {l₀ : ℝ}
    (hl₀ : IsLeast (positiveSpectrum M₀) l₀) (hb : 3*(n:ℝ)/4 < l₀) :
    ∃ (M : ℕ → Set (E (n+2))) (l : ℕ → ℝ),
      (∀ i,Hypersurface (M i) ∧ IsLeast (positiveSpectrum (M i)) (l i)) ∧
      Tendsto l atTop (𝓝 ((n:ℝ)/2)) ∧ ¬ Selected M := by
  obtain ⟨M,l,hM,hl⟩ := happroach
  let A : ℕ → Set (E (n+2)) := Nat.rec M₀ (fun i _ => M i)
  let a : ℕ → ℝ := Nat.rec l₀ (fun i _ => l i)
  refine ⟨A,a,?_,?_,not_selected_of_first_above A 0 hM₀ hl₀ hb⟩
  · intro i
    cases i with
    | zero => exact ⟨hM₀,hl₀⟩
    | succ i => exact hM i
  · have hshift : Tendsto (a ∘ Nat.succ) atTop (𝓝 ((n:ℝ)/2)) := hl
    exact (tendsto_add_atTop_iff_nat 1).1 hshift

end YauGap.Frequency
