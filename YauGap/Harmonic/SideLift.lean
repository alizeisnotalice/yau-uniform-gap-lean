module

public import YauGap.Harmonic.SideJet
public import YauGap.Harmonic.Variational

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter MeasureTheory Set

namespace YauGap.Harmonic

variable {n : ℕ} {D : Set (E (n + 2))}

/-- Coercivity on the entire zero-boundary graph space follows from the spherical
Dirichlet Poincaré inequality on smooth tests. -/
theorem side_variations_coercive (hD : MeasurableSet D) {O : Set (E (n + 2))}
    (hO : IsOpen O) (hO' : (unitSphere n ∩ O).Nonempty) (hDO : Disjoint (unitSphere n ∩ O) D) :
    IsCoercive (variationForm (sideGradientL2 D) (sideVariations D)) := by
  obtain ⟨C, hC, hP⟩ := side_dirichlet_poincare hD hO hO' hDO
  let c := (C + 1)⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  have hcEq : c * (C + 1) = 1 := inv_mul_cancel₀ (by positivity)
  apply coercive_variationForm (sideGradientL2 D) (sideVariations D) hc
  let S : Set (SideJetSpace D) := {p | c * ‖p‖ ^ 2 ≤ ‖sideGradientL2 D p‖ ^ 2}
  have hS : IsClosed S := isClosed_le (continuous_const.mul (continuous_norm.pow 2))
    ((sideGradientL2 D).continuous.norm.pow 2)
  have htest : (sideTestJets D : Set (SideJetSpace D)) ⊆ S := by
    rintro _ ⟨f, hf, hs, rfl⟩
    change c * ‖sideJetL2 D f hf‖ ^ 2 ≤ ‖sideGradientL2 D (sideJetL2 D f hf)‖ ^ 2
    rw [sideJetL2_norm_sq, sideGradientL2_sideJetL2_norm_sq]
    let E := ∫ x, ‖Geometry.roundGradient f x‖ ^ 2 ∂sideMeasure D
    calc
      c * ((∫ x, f x ^ 2 ∂sideMeasure D) + E) ≤ c * (C * E + E) :=
        mul_le_mul_of_nonneg_left (add_le_add_left (hP f hf hs) E) hc.le
      _ = E := by rw [← add_one_mul, ← mul_assoc, hcEq, one_mul]
  exact fun w => closure_minimal htest hS w.property

/-- The round weak Dirichlet extension of the boundary lift `f` on a side. -/
def harmonicSideJet (D : Set (E (n + 2))) (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    SideJetSpace D :=
  variationalLift (sideGradientL2 D) (sideVariations D) (sideJetL2 D f hf)

theorem harmonicSideJet_same_trace (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    harmonicSideJet D f hf - sideJetL2 D f hf ∈ sideVariations D :=
  variationalLift_sub_mem (sideGradientL2 D) (sideVariations D) (sideJetL2 D f hf)

theorem harmonicSideJet_weak (hC : IsCoercive (variationForm (sideGradientL2 D) (sideVariations D)))
    (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) {g : E (n + 2) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : sideSupported D g) :
    (∫ x, ⟪sideGradientL2 D (harmonicSideJet D f hf) x, Geometry.roundGradient g x⟫_ℝ ∂sideMeasure D) = 0 := by
  have hw := variationalLift_weak (sideGradientL2 D) (sideVariations D) hC (sideJetL2 D f hf)
    ⟨sideJetL2 D g hg, sideJetL2_mem_variations hg hs⟩
  change ⟪sideGradientL2 D (harmonicSideJet D f hf), sideGradientL2 D (sideJetL2 D g hg)⟫_ℝ = 0 at hw
  rw [L2.inner_def] at hw
  refine (integral_congr_ae ?_).trans hw
  filter_upwards [sideGradientL2_sideJetL2_ae (D := D) g hg] with x hx
  rw [hx]

theorem harmonicSideJet_minimal
    (hC : IsCoercive (variationForm (sideGradientL2 D) (sideVariations D)))
    (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) {q : SideJetSpace D} (hq : q - sideJetL2 D f hf ∈ sideVariations D) :
    ‖sideGradientL2 D (harmonicSideJet D f hf)‖ ^ 2 ≤ ‖sideGradientL2 D q‖ ^ 2 :=
  variationalLift_minimal (sideGradientL2 D) (sideVariations D) hC (sideJetL2 D f hf) q hq

theorem harmonicSideJet_unique
    (hC : IsCoercive (variationForm (sideGradientL2 D) (sideVariations D)))
    (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) {q : SideJetSpace D} (hq : q - sideJetL2 D f hf ∈ sideVariations D)
    (he : ‖sideGradientL2 D q‖ ^ 2 ≤ ‖sideGradientL2 D (harmonicSideJet D f hf)‖ ^ 2) :
    q = harmonicSideJet D f hf :=
  variationalLift_unique (sideGradientL2 D) (sideVariations D) hC (sideJetL2 D f hf) q hq he

/-- The affine trace condition has actual smooth approximants with the prescribed pointwise
boundary value. For two sides, the same ambient lift prescribes their common trace. -/
theorem exists_smooth_approximants_of_same_trace {M : Set (E (n + 2))}
    (hMS : M ⊆ unitSphere n) (hMD : Disjoint M D)
    (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) {p : SideJetSpace D}
    (hp : p - sideJetL2 D f hf ∈ sideVariations D) :
    ∃ s : ℕ → E (n + 2) → ℝ, ∃ hs : ∀ j, ContDiff ℝ ∞ (s j),
      (∀ j, EqOn (s j) f M) ∧ Tendsto (fun j => sideJetL2 D (s j) (hs j)) atTop (𝓝 p) := by
  have hclosure : p - sideJetL2 D f hf ∈ closure (sideTestJets D : Set (SideJetSpace D)) := hp
  obtain ⟨q, hq, hqT⟩ := mem_closure_iff_seq_limit.mp hclosure
  have hdata (j : ℕ) : ∃ g : E (n + 2) → ℝ, ∃ hg : ContDiff ℝ ∞ g,
      sideSupported D g ∧ q j = sideJetL2 D g hg := hq j
  choose g hg hgD hEq using hdata
  refine ⟨fun j x => f x + g j x, fun j => hf.add (hg j), ?_, ?_⟩
  · intro j x hx
    have hzero : g j x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => Set.disjoint_left.mp hMD hx (hgD j ⟨h, hMS hx⟩))
    simp [hzero]
  · have hConst : Tendsto (fun _ : ℕ => sideJetL2 D f hf) atTop (𝓝 (sideJetL2 D f hf)) :=
      tendsto_const_nhds
    have hlimit := hConst.add hqT
    rw [show sideJetL2 D f hf + (p - sideJetL2 D f hf) = p by abel] at hlimit
    exact hlimit.congr fun j => by rw [hEq j, sideJetL2_add hf (hg j)]

/-- On two disjoint nonempty spherical open sides, both weak harmonic extensions
minimize the sum of the two actual bulk Dirichlet energies. -/
theorem two_sided_variational_minimum {D₁ D₂ : Set (E (n + 2))}
    (hdisj : Disjoint D₁ D₂) (h₁ : D₁.Nonempty) (h₂ : D₂.Nonempty)
    {O₁ O₂ : Set (E (n + 2))} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (hD₁ : D₁ = unitSphere n ∩ O₁) (hD₂ : D₂ = unitSphere n ∩ O₂)
    (f : E (n + 2) → ℝ) (hf : ContDiff ℝ ∞ f) :
    IsCoercive (variationForm (sideGradientL2 D₁) (sideVariations D₁)) ∧
    IsCoercive (variationForm (sideGradientL2 D₂) (sideVariations D₂)) ∧
    ∀ q₁ : SideJetSpace D₁, ∀ q₂ : SideJetSpace D₂,
      q₁ - sideJetL2 D₁ f hf ∈ sideVariations D₁ → q₂ - sideJetL2 D₂ f hf ∈ sideVariations D₂ →
      ‖sideGradientL2 D₁ (harmonicSideJet D₁ f hf)‖ ^ 2 +
        ‖sideGradientL2 D₂ (harmonicSideJet D₂ f hf)‖ ^ 2 ≤
      ‖sideGradientL2 D₁ q₁‖ ^ 2 + ‖sideGradientL2 D₂ q₂‖ ^ 2 := by
  have hS := (isCompact_unitSphere n).measurableSet
  have hm₁ : MeasurableSet D₁ := hD₁.symm ▸ (hS.inter hO₁.measurableSet)
  have hm₂ : MeasurableSet D₂ := hD₂.symm ▸ (hS.inter hO₂.measurableSet)
  have hC₁ := side_variations_coercive hm₁ hO₂
    (hD₂ ▸ h₂) (hD₂ ▸ hdisj.symm)
  have hC₂ := side_variations_coercive hm₂ hO₁
    (hD₁ ▸ h₁) (hD₁ ▸ hdisj)
  exact ⟨hC₁, hC₂, fun _ _ hq₁ hq₂ =>
    add_le_add (harmonicSideJet_minimal hC₁ f hf hq₁) (harmonicSideJet_minimal hC₂ f hf hq₂)⟩

end YauGap.Harmonic
