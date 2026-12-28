module
public import YauGap.Rotation.CapBoundaryShellLimit

@[expose] public noncomputable section
open Set MeasureTheory Real Filter Metric MeasureTheory.Measure
open scoped Topology InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
local notation "S" => sphere (0:F) 1
local notation "T" y => (ℝ ∙ (y:F))ᗮ
local notation "ST" y => sphere (0:T y) 1

/-- Genuine bounded variation of the signed shell measures, uniform in physical
shell width, with no factor 1/t remaining after the actual coarea change. -/
theorem capBoundaryShell_abs_mass (n:ℕ) (hn:1≤n)
    (b:OrthonormalBasis (Fin (n+2)) ℝ F) (y:S) {v:F}
    (hv:‖v‖=1) (hyv:⟪(y:F),v⟫_ℝ=0)
    {ν:Measure (orthogonalStabilizer (y:F))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    {τ t:ℝ} (hτ:-1<τ) (ht:0<t) (hτt:τ+t<1)
    {W:ℝ→ℝ} (hW:Continuous W) (hWs:∀ u∉Icc (0:ℝ) 1,W u=0) :
    (∫ x, |W ((⟪(y:F),(x:F)⟫_ℝ-τ)/t)/t| ∂sphericalProbability F) ≤
      sphericalRadialAreaRatio F n * (∫ u in (0:ℝ)..1,|W u|) := by
  letI := capBoundaryShell_transverse_nontrivial y hv hyv
  simp_rw [abs_div,abs_of_pos ht]
  have h := capBoundaryShell_sphere n hn b y hv hyv (ν:=ν) hτ ht hτt hW.abs
    (fun u hu=>by simp [hWs u hu]) (g:=fun _=>1) continuous_const
  simp only [mul_one] at h
  rw [h]
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on zero_le_one
  · exact (continuous_const.mul (hW.abs.mul
      ((Real.continuous_sin.comp (Real.continuous_arccos.comp (continuous_const.add
        (continuous_const.mul continuous_id)))).pow _))).intervalIntegrable _ _
  · exact (hW.abs.const_mul _).intervalIntegrable _ _
  · intro u hu
    have hs:0≤Real.sin (Real.arccos (τ+t*u)):=Real.sin_nonneg_of_mem_Icc
      ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ hs (Real.sin_le_one _))) (sphericalRadialAreaRatio_pos n).le

end YauGap.Rotation
