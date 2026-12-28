module
public import YauGap.Rotation.CapBoundaryShellRadial
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public noncomputable section
open Set MeasureTheory Metric Real Filter MeasureTheory.Measure
open scoped Topology InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
local notation "S" => sphere (0:F) 1
local notation "T" y => (ℝ ∙ (y:F))ᗮ
local notation "ST" y => sphere (0:T y) 1

theorem capBoundaryShell_transverse_nontrivial (y:S) {v:F} (hv:‖v‖=1)
    (hyv:⟪(y:F),v⟫_ℝ=0) : Nontrivial (T y) := by
  let z : T y := ⟨v, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hyv⟩
  refine ⟨⟨z, 0, ?_⟩⟩
  intro hz
  have hh := congrArg norm hz
  change ‖v‖ = ‖(0:T y)‖ at hh
  simp [hv] at hh

/-- A signed compact profile has a genuine spherical-shell transport identity.
The two-sided support assumption is on the scalar profile alone. -/
theorem capBoundaryShell_sphere (n:ℕ) (hn:1≤n)
    (b:OrthonormalBasis (Fin (n+2)) ℝ F) (y:S) {v:F}
    (hv:‖v‖=1) (hyv:⟪(y:F),v⟫_ℝ=0)
    {ν:Measure (orthogonalStabilizer (y:F))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    {τ t:ℝ} (hτ:-1<τ) (ht:0<t) (hτt:τ+t<1)
    {W:ℝ→ℝ} (hW:Continuous W) (hWs:∀ u∉Icc (0:ℝ) 1,W u=0)
    {g:S→ℝ} (hg:Continuous g) :
    (∫ x, W ((⟪(y:F),(x:F)⟫_ℝ-τ)/t)/t * g x ∂sphericalProbability F) =
      ∫ w:ST y, (∫ u in (0:ℝ)..1, sphericalRadialAreaRatio F n *
        (W u * Real.sin (Real.arccos (τ+t*u))^(n-1) *
          g (meridianSpherePoint y (Real.arccos (τ+t*u)) w)))
        ∂sphericalProbability (T y) := by
  letI := capBoundaryShell_transverse_nontrivial y hv hyv
  let M := meridianProductVolume y
  haveI : IsFiniteMeasure M := meridianProductVolume_isFinite y
  let G (x:S) := W ((⟪(y:F),(x:F)⟫_ℝ-τ)/t)/t * g x
  have hG:Continuous G:= ((hW.comp (((continuous_const.inner continuous_subtypeVal).sub
      continuous_const).div_const t)).div_const t).mul hg
  let d (a:ℝ):ℝ := sphericalRadialAreaRatio F n * Real.sin a^n
  have hd:Continuous d:=continuous_const.mul (Real.continuous_sin.pow n)
  have hc : Continuous (fun p:ℝ×ST y=>d p.1*G (meridianSpherePoint y p.1 p.2)) :=
    (hd.comp continuous_fst).mul (hG.comp (continuous_meridianSpherePoint y))
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨A,hA⟩ := isCompact_univ.bddAbove_image (f:=fun x:S=>‖G x‖) hG.norm.continuousOn
  have hAb (x:S):‖G x‖≤max 0 A:=(hA (mem_image_of_mem _ (mem_univ _))).trans (le_max_right _ _)
  have hi : Integrable (fun p:ℝ×ST y=>d p.1*G (meridianSpherePoint y p.1 p.2)) M := by
    apply Integrable.of_bound hc.aestronglyMeasurable (sphericalRadialAreaRatio F n * max 0 A)
    refine ae_of_all _ fun p=>?_
    rw [norm_mul]
    have hD : ‖d p.1‖≤sphericalRadialAreaRatio F n := by
      simp only [d,norm_mul,Real.norm_of_nonneg (sphericalRadialAreaRatio_pos n).le,norm_pow]
      exact mul_le_of_le_one_right (sphericalRadialAreaRatio_pos n).le
        (pow_le_one₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one p.1))
    exact mul_le_mul hD (hAb _) (norm_nonneg _) (sphericalRadialAreaRatio_pos n).le
  obtain ⟨_,he⟩:=integral_sphericalProbability_meridian n b y hv hyv (ν:=ν) hG.measurable hi
  change (∫ x,G x ∂sphericalProbability F)=_
  rw [he]
  apply integral_congr_ae
  refine ae_of_all _ fun w=>?_
  have hE : EqOn (fun a=>d a*G (meridianSpherePoint y a w))
      (fun a=>sphericalRadialAreaRatio F n *
        (Real.sin a^n*(W ((Real.cos a-τ)/t)/t)*g (meridianSpherePoint y a w))) (Ioo 0 π) := by
    intro a ha
    dsimp [G,d]
    rw [inner_pole_planarArc (mem_sphere_zero_iff_norm.mp y.property)
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (w:T y).property)]
    ring
  change (∫ a in Ioo 0 π,d a*G (meridianSpherePoint y a w)) =
    (∫ u in (0:ℝ)..1, sphericalRadialAreaRatio F n *
       (W u*Real.sin (Real.arccos (τ+t*u))^(n-1)*g (meridianSpherePoint y (Real.arccos (τ+t*u)) w)))
  rw [setIntegral_congr_fun measurableSet_Ioo hE,
    ←integral_Ioc_eq_integral_Ioo, ←intervalIntegral.integral_of_le pi_pos.le,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  congr 1
  exact capBoundaryShell_radial n hn hτ ht hτt hW
    (hg.comp ((continuous_meridianSpherePoint y).comp (continuous_id.prodMk continuous_const))) hWs

end YauGap.Rotation
