module
public import YauGap.Sampling.LocalPhysicalDensityNormalize

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation
open Metric Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology

variable {n : ℕ} {M : Set (E (n+2))} {c : Round n→Bool}

theorem glueSphereRegions_const_mul (B : Bool→E (n+2)→ℝ) (α : ℝ) :
    glueSphereRegions M c (fun s y=>α*B s y)=fun y=>α*glueSphereRegions M c B y := by
  funext y
  classical
  by_cases h:y∈region M c false <;> simp [glueSphereRegions,h]

theorem localPhysical_two_charge_equations (ρ : Measure (E (n+2))) (U : Set (E (n+2)))
    (Z₀ Z₁ Z₂ : E (n+2)→ℝ) (δ : ℝ) (hδ : 0<δ)
    (hE₁ : localPositiveSourceDistribution ρ U Z₁ (fun y=>Z₀ y-Z₁ y))
    (hE₂ : localPositiveSourceDistribution ρ U Z₂ (fun y=>Z₁ y-Z₂ y)) :
    localPositiveSourceDistribution (ENNReal.ofReal δ⁻¹•ρ) U (fun y=>δ*Z₁ y)
      (fun y=>δ^2*Z₀ y-δ*(δ*Z₁ y)) ∧
    localPositiveSourceDistribution (ENNReal.ofReal δ⁻¹•ρ) U Z₂
      (fun y=>δ*Z₁ y-δ*Z₂ y) := by
  constructor
  · simpa only [pow_two] using localPositiveSourceDistribution_scale ρ U Z₁ Z₀ hE₁ δ δ hδ
  · simpa only [one_mul] using localPositiveSourceDistribution_scale ρ U Z₂ Z₁ hE₂ δ 1 hδ

/-- The two literal charge densities have uniform size as soon as
the three physical value budgets are available. -/
theorem localPhysical_two_charge_bounds (Z₀ Z₁ Z₂ : E (n+2)→ℝ) (δ D A J : ℝ)
    (hδ : 0≤δ) (hD : δ≤D) (hA : 0≤A) (hJ : 0≤J)
    (S : Set (E (n+2)))
    (h0 : ∀ y∈S,0≤Z₀ y ∧ δ^2*Z₀ y≤A*J)
    (h1 : ∀ y∈S,0≤Z₁ y ∧ δ*Z₁ y≤A*J)
    (h2 : ∀ y∈S,0≤Z₂ y ∧ Z₂ y≤A*J) :
    ∀ y∈S, |δ*Z₁ y|+|δ^2*Z₀ y-δ*(δ*Z₁ y)|≤(2+D)*A*J ∧
      |Z₂ y|+|δ*Z₁ y-δ*Z₂ y|≤(2+D)*A*J := by
  intro y hy
  obtain ⟨h0n,h0b⟩:=h0 y hy
  obtain ⟨h1n,h1b⟩:=h1 y hy
  obtain ⟨h2n,h2b⟩:=h2 y hy
  have h1n' : 0≤δ*Z₁ y:=mul_nonneg hδ h1n
  have h0n' : 0≤δ^2*Z₀ y:=mul_nonneg (sq_nonneg δ) h0n
  have h1n'' : 0≤δ*(δ*Z₁ y):=mul_nonneg hδ h1n'
  have h2n' : 0≤δ*Z₂ y:=mul_nonneg hδ h2n
  have hD0 : 0≤D:=hδ.trans hD
  have h1b' : δ*(δ*Z₁ y)≤D*(A*J):=
    (mul_le_mul_of_nonneg_left h1b hδ).trans (mul_le_mul_of_nonneg_right hD (mul_nonneg hA hJ))
  have h2b' : δ*Z₂ y≤D*(A*J):=
    (mul_le_mul_of_nonneg_left h2b hδ).trans (mul_le_mul_of_nonneg_right hD (mul_nonneg hA hJ))
  constructor
  · rw [abs_of_nonneg h1n']
    have h:=abs_sub_le (δ^2*Z₀ y) 0 (δ*(δ*Z₁ y))
    rw [sub_zero,zero_sub,abs_of_nonneg h0n',abs_neg,abs_of_nonneg h1n''] at h
    linarith
  · rw [abs_of_nonneg h2n]
    have h:=abs_sub_le (δ*Z₁ y) 0 (δ*Z₂ y)
    rw [sub_zero,zero_sub,abs_of_nonneg h1n',abs_neg,abs_of_nonneg h2n'] at h
    linarith

theorem localPhysical_two_charge_modulus (Z₁ Z₂ : E (n+2)→ℝ) (δ D L : ℝ)
    (hδ : 0≤δ) (hD : δ≤D) (hL : 0≤L)
    (x y : E (n+2)) (h1 : |δ*Z₁ x-δ*Z₁ y|≤L) (h2 : |Z₂ x-Z₂ y|≤L) :
    |(δ*Z₁ x-δ*Z₂ x)-(δ*Z₁ y-δ*Z₂ y)|≤(1+D)*L := by
  rw [show δ*Z₁ x-δ*Z₂ x-(δ*Z₁ y-δ*Z₂ y)=
    (δ*Z₁ x-δ*Z₁ y)-δ*(Z₂ x-Z₂ y) by ring]
  have h:=abs_sub_le (δ*Z₁ x-δ*Z₁ y) 0 (δ*(Z₂ x-Z₂ y))
  rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg hδ] at h
  have h' : δ*|Z₂ x-Z₂ y|≤D*L :=
    (mul_le_mul_of_nonneg_left h2 hδ).trans (mul_le_mul_of_nonneg_right hD hL)
  linarith

end YauGap.Sampling
