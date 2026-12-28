module

public import YauGap.Geometry.ReillyNormal
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

open scoped ContDiff InnerProductSpace Topology
open Filter Function

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

/-- The spherical normal exponential parametrization along a hypersurface chart. -/
def sphericalNormalStrip (X ν : LocalModel n → LocalAmbient n)
    (p : LocalModel n × ℝ) : LocalAmbient n :=
  Real.cos p.2 • X p.1 + Real.sin p.2 • ν p.1

theorem sphericalNormalStrip_zero (X ν : LocalModel n → LocalAmbient n) (x : LocalModel n) :
    sphericalNormalStrip X ν (x, 0) = X x := by
  simp [sphericalNormalStrip]

theorem sphericalNormalStrip_norm {X ν : LocalModel n → LocalAmbient n}
    {x : LocalModel n} (hX : ‖X x‖ = 1) (hν : ‖ν x‖ = 1)
    (horth : ⟪X x, ν x⟫_ℝ = 0) (t : ℝ) :
    ‖sphericalNormalStrip X ν (x, t)‖ = 1 := by
  have horth' : ⟪ν x, X x⟫_ℝ = 0 := (real_inner_comm _ _).trans horth
  have hsq : ‖sphericalNormalStrip X ν (x, t)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold sphericalNormalStrip
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      horth, horth', mul_zero, zero_add, add_zero, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_eq_abs, hX, hν, mul_one, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq t]
  simpa [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hsq

theorem contDiffAt_sphericalNormalStrip
    {X ν : LocalModel n → LocalAmbient n} {x : LocalModel n} {t : ℝ} {k : ℕ∞ω}
    (hX : ContDiffAt ℝ k X x) (hν : ContDiffAt ℝ k ν x) :
    ContDiffAt ℝ k (sphericalNormalStrip X ν) (x, t) := by
  have hF : ContDiffAt ℝ k (X ∘ Prod.fst) (x, t) := hX.comp _ contDiff_fst.contDiffAt
  have hN : ContDiffAt ℝ k (ν ∘ Prod.fst) (x, t) := hν.comp _ contDiff_fst.contDiffAt
  have hC : ContDiffAt ℝ k (Real.cos ∘ Prod.snd) (x, t) :=
    Real.contDiff_cos.contDiffAt.comp _ contDiff_snd.contDiffAt
  have hS : ContDiffAt ℝ k (Real.sin ∘ Prod.snd) (x, t) :=
    Real.contDiff_sin.contDiffAt.comp _ contDiff_snd.contDiffAt
  exact (hC.smul hF).add (hS.smul hN)

/-- At the zero section, the normal-strip differential is the original tangent map
plus the normal vector times the transverse coordinate. -/
theorem fderiv_sphericalNormalStrip_zero
    {X ν : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : DifferentiableAt ℝ X x) (hν : DifferentiableAt ℝ ν x)
    (p : LocalModel n × ℝ) :
    fderiv ℝ (sphericalNormalStrip X ν) (x, 0) p = fderiv ℝ X x p.1 + p.2 • ν x := by
  let d₁ := ContinuousLinearMap.fst ℝ (LocalModel n) ℝ
  let d₂ := ContinuousLinearMap.snd ℝ (LocalModel n) ℝ
  have hF := hX.hasFDerivAt.comp (x, (0 : ℝ)) d₁.hasFDerivAt
  have hN := hν.hasFDerivAt.comp (x, (0 : ℝ)) d₁.hasFDerivAt
  have hC := (Real.hasDerivAt_cos (0 : ℝ)).hasFDerivAt.comp (x, (0 : ℝ)) d₂.hasFDerivAt
  have hS := (Real.hasDerivAt_sin (0 : ℝ)).hasFDerivAt.comp (x, (0 : ℝ)) d₂.hasFDerivAt
  have h := congrArg (fun L : (LocalModel n × ℝ) →L[ℝ] LocalAmbient n => L p)
    ((hC.smul hF).add (hS.smul hN)).fderiv
  change fderiv ℝ (sphericalNormalStrip X ν) (x, 0) p =
    (Real.cos 0 • fderiv ℝ X x p.1 + (p.2 * (-Real.sin 0)) • X x) +
      (Real.sin 0 • fderiv ℝ ν x p.1 + (p.2 * Real.cos 0) • ν x) at h
  simpa using h

theorem fderiv_sphericalNormalStrip_zero_injective
    {X ν : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : DifferentiableAt ℝ X x) (hν : DifferentiableAt ℝ ν x)
    (himm : Injective (fderiv ℝ X x)) (hνnorm : ‖ν x‖ = 1)
    (hνmem : ν x ∈ sphericalNormalSpace X x) :
    Injective (fderiv ℝ (sphericalNormalStrip X ν) (x, 0)) := by
  intro p q hpq
  rw [fderiv_sphericalNormalStrip_zero hX hν p, fderiv_sphericalNormalStrip_zero hX hν q] at hpq
  have hOrth (u : LocalModel n) : ⟪ν x, fderiv ℝ X x u⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp hνmem.1 _ ⟨u, rfl⟩
  have h := congrArg (fun w => ⟪ν x, w⟫_ℝ) hpq
  simp only [inner_add_right, hOrth, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hνnorm, one_pow, mul_one, zero_add] at h
  rw [h] at hpq
  exact Prod.ext (himm (add_right_cancel hpq)) h

/-- There is a smooth spherical normal strip near each regular chart point,
with injective differential and with the hypersurface chart as its zero section. -/
theorem exists_sphericalNormalStrip
    {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : ContDiffAt ℝ ∞ X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : ∀ᶠ y in 𝓝 x, Injective (fderiv ℝ X y)) :
    ∃ ν : LocalModel n → LocalAmbient n,
      ContDiffAt ℝ ∞ (sphericalNormalStrip X ν) (x, (0 : ℝ)) ∧
      Injective (fderiv ℝ (sphericalNormalStrip X ν) (x, 0)) ∧
      (∀ᶠ p in 𝓝 (x, (0 : ℝ)), ‖sphericalNormalStrip X ν p‖ = 1) ∧
      (∀ y, sphericalNormalStrip X ν (y, 0) = X y) := by
  obtain ⟨ν, hν, hνnear⟩ := exists_smoothLocalUnitNormal hX hs himm
  refine ⟨ν, contDiffAt_sphericalNormalStrip hX hν, ?_, ?_, sphericalNormalStrip_zero X ν⟩
  · exact fderiv_sphericalNormalStrip_zero_injective (hX.differentiableAt (by simp))
      (hν.differentiableAt (by simp)) himm.self_of_nhds hνnear.self_of_nhds.1
      hνnear.self_of_nhds.2
  · have hfst : Tendsto Prod.fst (𝓝 (x, (0 : ℝ))) (𝓝 x) := continuous_fst.continuousAt
    filter_upwards [hfst.eventually hs, hfst.eventually hνnear] with p hp hνp
    exact sphericalNormalStrip_norm hp hνp.1
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hνp.2.2) p.2

end

end YauGap.Geometry
