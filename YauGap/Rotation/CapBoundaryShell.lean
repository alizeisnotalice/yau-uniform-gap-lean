module
public import YauGap.Rotation.CapBoundaryShellMass
public import YauGap.Rotation.CapBoundaryShellProfile

@[expose] public noncomputable section
open Set MeasureTheory Real Filter Metric MeasureTheory.Measure
open scoped Topology InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
local notation "S" => sphere (0:F) 1
local notation "T" y => (ℝ ∙ (y:F))ᗮ
local notation "ST" y => sphere (0:T y) 1

def capBoundaryMass (n:ℕ) (y:S) (τ:ℝ) (g:S→ℝ):ℝ:=
    sphericalRadialAreaRatio F n * Real.sin (Real.arccos τ)^(n-1) *
      (∫ w:ST y,g (meridianSpherePoint y (Real.arccos τ) w) ∂sphericalProbability (T y))

theorem capBoundaryMass_rpow (n:ℕ) (hn:1≤n) (y:S) (τ:ℝ)
    (hτ:τ∈Icc (-1:ℝ) 1) (g:S→ℝ):
    capBoundaryMass n y τ g=sphericalRadialAreaRatio F n *
      (1-τ^2)^(((n:ℝ)-1)/2) *
      (∫ w:ST y,g (meridianSpherePoint y (Real.arccos τ) w) ∂sphericalProbability (T y)) := by
  have hb:0≤1-τ^2:=sub_nonneg.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hτ.2) (by linarith [hτ.1] : 0≤1+τ)])
  unfold capBoundaryMass
  rw [Real.sin_arccos,Real.sqrt_eq_rpow,←Real.rpow_natCast,←Real.rpow_mul hb,Nat.cast_sub hn]
  have he : (1/2:ℝ)*((n:ℝ)-1)=((n:ℝ)-1)/2 := by ring
  simp only [Nat.cast_one,he]

theorem capBoundaryShell_deriv_tendsto (n:ℕ) (hn:1≤n)
    (b:OrthonormalBasis (Fin (n+2)) ℝ F) (y:S) {v:F}
    (hv:‖v‖=1) (hyv:⟪(y:F),v⟫_ℝ=0)
    {ν:Measure (orthogonalStabilizer (y:F))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    {τ:ℝ} (hτ:-1<τ) (hτ1:τ<1)
    {t:ℕ→ℝ} (ht:∀j,0<t j) (ht0:Tendsto t atTop (𝓝 0))
    {g:S→ℝ} (hg:Continuous g) :
    Tendsto (fun j=>∫ x, deriv (fun s:ℝ=>Real.smoothTransition (s/t j))
      (⟪(y:F),(x:F)⟫_ℝ-τ)*g x ∂sphericalProbability F)
      atTop (𝓝 (capBoundaryMass n y τ g)) := by
  simp_rw [capTransition_deriv_scaled (ht _)]
  simpa only [capTransitionProfile1_mass,mul_one,capBoundaryMass] using
    capBoundaryShell_profile_tendsto n hn b y hv hyv (ν:=ν) hτ hτ1 ht ht0
      capTransitionProfile1_continuous capTransitionProfile1_zero hg

theorem capBoundaryShell_second_tendsto (n:ℕ) (hn:1≤n)
    (b:OrthonormalBasis (Fin (n+2)) ℝ F) (y:S) {v:F}
    (hv:‖v‖=1) (hyv:⟪(y:F),v⟫_ℝ=0)
    {ν:Measure (orthogonalStabilizer (y:F))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    {τ:ℝ} (hτ:-1<τ) (hτ1:τ<1)
    {t:ℕ→ℝ} (ht:∀j,0<t j) (ht0:Tendsto t atTop (𝓝 0))
    {g:S→ℝ} (hg:Continuous g) :
    Tendsto (fun j=>∫ x, (-(⟪(y:F),(x:F)⟫_ℝ-τ)*
      deriv (deriv (fun s:ℝ=>Real.smoothTransition (s/t j))) (⟪(y:F),(x:F)⟫_ℝ-τ))*g x
      ∂sphericalProbability F) atTop (𝓝 (capBoundaryMass n y τ g)) := by
  simp_rw [capTransition_second_scaled (ht _)]
  simpa only [capTransitionProfile2_mass,mul_one,capBoundaryMass] using
    capBoundaryShell_profile_tendsto n hn b y hv hyv (ν:=ν) hτ hτ1 ht ht0
      capTransitionProfile2_continuous capTransitionProfile2_zero hg

theorem capBoundaryShell_combo_tendsto (n:ℕ) (hn:1≤n)
    (b:OrthonormalBasis (Fin (n+2)) ℝ F) (y:S) {v:F}
    (hv:‖v‖=1) (hyv:⟪(y:F),v⟫_ℝ=0)
    {ν:Measure (orthogonalStabilizer (y:F))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    {τ:ℝ} (hτ:-1<τ) (hτ1:τ<1)
    {t:ℕ→ℝ} (ht:∀j,0<t j) (ht0:Tendsto t atTop (𝓝 0))
    {g:S→ℝ} (hg:Continuous g) :
    Tendsto (fun j=>∫ x, (2*deriv (fun s:ℝ=>Real.smoothTransition (s/t j)) (⟪(y:F),(x:F)⟫_ℝ-τ)+
      (⟪(y:F),(x:F)⟫_ℝ-τ)*deriv (deriv (fun s:ℝ=>Real.smoothTransition (s/t j)))
      (⟪(y:F),(x:F)⟫_ℝ-τ))*g x ∂sphericalProbability F) atTop (𝓝 (capBoundaryMass n y τ g)) := by
  simp_rw [capTransition_combo_scaled (ht _)]
  simpa only [capTransitionProfile3_mass,mul_one,capBoundaryMass] using
    capBoundaryShell_profile_tendsto n hn b y hv hyv (ν:=ν) hτ hτ1 ht ht0
      capTransitionProfile3_continuous capTransitionProfile3_zero hg

end YauGap.Rotation
