module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.GroupTheory.GroupAction.Basic

@[expose] public section

open MeasureTheory Function
open scoped ENNReal

namespace YauGap.Rotation

noncomputable section

variable {G H X : Type*} [Group G] [Group H] [MeasurableSpace G] [MeasurableSpace H]
  [MeasurableSpace X] [MeasurableMul₂ G] [MeasurableMul H]

/-- Integration along right cosets of a subgroup with its probability Haar measure.

The base measure is the pushforward of the group measure by the coset evaluation map.
The representative is only required to be measurable. -/
theorem lintegral_coset_disintegration {μ : Measure G} [IsFiniteMeasure μ]
    [Measure.IsMulRightInvariant μ] {ν : Measure H} [IsProbabilityMeasure ν]
    [Measure.IsMulLeftInvariant ν] {i : H →* G} (hi : Measurable i)
    {p : G → X} (hp : Measurable p) {s : X → G} (hs : Measurable s)
    (hcoset : ∀ g : G, ∃ a : H, g = s (p g) * i a)
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ g, f g ∂μ) =
      ∫⁻ x, (∫⁻ a, f (s x * i a) ∂ν) ∂(μ.map p) := by
  have hprod : Measurable (fun z : G × H ↦ f (z.1 * i z.2)) :=
    hf.comp (measurable_fst.mul (hi.comp measurable_snd))
  have hprod' : Measurable (fun z : X × H ↦ f (s z.1 * i z.2)) :=
    hf.comp ((hs.comp measurable_fst).mul (hi.comp measurable_snd))
  have hbase : Measurable (fun x ↦ ∫⁻ a, f (s x * i a) ∂ν) :=
    hprod'.lintegral_prod_right'
  have hfib (g : G) : (∫⁻ a, f (g * i a) ∂ν) = ∫⁻ a, f (s (p g) * i a) ∂ν := by
    obtain ⟨a, ha⟩ := hcoset g
    have hm : Measurable (fun h : H ↦ f (s (p g) * i h)) :=
      hf.comp (measurable_const.mul hi)
    calc
      _ = ∫⁻ h, f (s (p g) * i (a * h)) ∂ν := by
        apply lintegral_congr
        intro h
        rw [map_mul, ← mul_assoc]
        exact congrArg (fun k ↦ f (k * i h)) ha
      _ = _ := (measurePreserving_mul_left ν a).lintegral_comp hm
  rw [lintegral_map hbase hp]
  simp_rw [← hfib]
  rw [lintegral_lintegral_swap (f := fun g a ↦ f (g * i a)) hprod.aemeasurable]
  have hright (a : H) : (∫⁻ g, f (g * i a) ∂μ) = ∫⁻ g, f g ∂μ :=
    (measurePreserving_mul_right μ (i a)).lintegral_comp hf
  simp only [hright, lintegral_const, measure_univ, mul_one]

omit [MeasurableSpace G] [MeasurableSpace X] [MeasurableMul₂ G] in
/-- The coset identity for an evaluation map associated with a group action. -/
theorem exists_stabilizer_factor [MulAction G X] (y : X) {s : X → G}
    (hs : ∀ x, s x • y = x) (g : G) :
    ∃ a : MulAction.stabilizer G y, g = s (g • y) * (a : G) := by
  have ha : (s (g • y))⁻¹ * g ∈ MulAction.stabilizer G y := by
    change ((s (g • y))⁻¹ * g) • y = y
    rw [mul_smul, inv_smul_eq_iff]
    exact (hs (g • y)).symm
  exact ⟨⟨_, ha⟩, by simp⟩

/-- Invariant probability on a transitive measurable orbit is its Haar pushforward. -/
theorem invariant_probability_eq_orbit_pushforward [MulAction G X] (y : X)
    {μ : Measure G} [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
    {ν : Measure X} [IsProbabilityMeasure ν]
    (hEval : Measurable (fun g : G ↦ g • y))
    (hAction : Measurable (fun p : G × X ↦ p.1 • p.2))
    (hInv : ∀ g : G, MeasurePreserving (fun x : X ↦ g • x) ν ν)
    (hTrans : ∀ x : X, ∃ a : G, a • y = x) :
    ν = μ.map (fun g : G ↦ g • y) := by
  ext s hs
  let f : X → ENNReal := s.indicator 1
  have hf : Measurable f := measurable_const.indicator hs
  have h₁ (g : G) : (∫⁻ x, f (g • x) ∂ν) = ∫⁻ x, f x ∂ν := (hInv g).lintegral_comp hf
  have h₂ (x : X) : (∫⁻ g, f (g • x) ∂μ) = ∫⁻ g, f (g • y) ∂μ := by
    obtain ⟨a, rfl⟩ := hTrans x
    calc
      (∫⁻ g : G, f (g • a • y) ∂μ) =
          ∫⁻ g : G, (f ∘ fun k : G ↦ k • y) (g * a) ∂μ := by
        simp only [Function.comp_apply, mul_smul]
      _ = _ := (measurePreserving_mul_right μ a).lintegral_comp (hf.comp hEval)
  calc
    ν s = ∫⁻ x, f x ∂ν := (lintegral_indicator_one hs).symm
    _ = ∫⁻ g, (∫⁻ x, f (g • x) ∂ν) ∂μ := by
      simp only [h₁, lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ x, (∫⁻ g, f (g • x) ∂μ) ∂ν :=
      lintegral_lintegral_swap (hf.comp hAction).aemeasurable
    _ = ∫⁻ g, f (g • y) ∂μ := by simp only [h₂, lintegral_const, measure_univ, mul_one]
    _ = (μ.map (fun g : G ↦ g • y)) s := by
      rw [← lintegral_map hf hEval, lintegral_indicator_one hs]

end

end YauGap.Rotation
