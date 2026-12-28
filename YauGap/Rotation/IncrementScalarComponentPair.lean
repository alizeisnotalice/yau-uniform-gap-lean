module
public import YauGap.Rotation.IncrementScalarTestBudget
public import YauGap.Rotation.IncrementWeakExteriorNormalized
public import YauGap.Limit.ActualIncrementDivergence

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V
set_option maxHeartbeats 1600000

/-- Exact weak scalar Laplace receiver for every actual tangent L² column.
Once the canonical divergence and curl identities are instantiated, the
only remaining lower-order term is the small-H¹ scalar b times a constant
ambient coordinate. -/
theorem increment_scalar_component_pair {H:S→V}(hH:MemLp H 2 ρ)
    (hTan:∀ᵐ x:S∂ρ,⟪(x:V),H x⟫_ℝ=0)
    {b:V→ℝ}(hb:ContDiff ℝ ∞ b)(e:V):
    let C:=incrementExteriorTestDiv (fun _=>e) (gradient b)
    let φ:=incrementScalarDivTest b e
    (∫x:S,(-roundLaplacian b x)*⟪H x,e⟫_ℝ∂ρ)=
      -(∫x:S,⟪H x,C x⟫_ℝ∂ρ)-
      (∫x:S,⟪H x,roundGradient φ x⟫_ℝ∂ρ)-
      ((n:ℝ)-1)*(∫x:S,b x*⟪H x,e⟫_ℝ∂ρ):=by
  dsimp only
  let C:=incrementExteriorTestDiv (fun _=>e) (gradient b)
  let φ:=incrementScalarDivTest b e
  have hφ:=increment_scalarDivTest_smooth hb e
  have hGrad:Continuous (roundGradient φ):=
    (contDiff_iff_contDiffAt.mpr (fun q=>contDiffAt_sphereProjectedGradient_of_contDiffAt hφ.contDiffAt):
      ContDiff ℝ ∞ (roundGradient φ)).continuous
  have hCeq(x:S):C x=
      roundLaplacian b x • roundProjection (x:V) e-roundGradient φ x-
      (((n:ℝ)-1)*b x) • roundProjection (x:V) e:=increment_scalar_test_identity hb e (mem_sphere_zero_iff_norm.mp x.property)
  have hProj:Continuous (fun x:S=>roundProjection (x:V) e):=by
    have hE:Continuous (fun x:S=>⟪e,(x:V)⟫_ℝ):=(innerSL ℝ e).continuous.comp continuous_subtypeVal
    exact continuous_const.sub (hE.smul continuous_subtypeVal)
  have hCC:Continuous (fun x:S=>C x):=by
    rw [show (fun x:S=>C x)=fun x:S=>roundLaplacian b x • roundProjection (x:V) e-
      roundGradient φ x-(((n:ℝ)-1)*b x) • roundProjection (x:V) e from funext hCeq]
    exact (((continuous_roundLaplacian hb).comp continuous_subtypeVal).smul hProj |>.sub
      (hGrad.comp continuous_subtypeVal)).sub
      ((continuous_const.mul (hb.continuous.comp continuous_subtypeVal)).smul hProj)
  have hPair {Y:S→V}(hY:Continuous Y):Integrable (fun x:S=>⟪H x,Y x⟫_ℝ) ρ:=by
    have hYm:MemLp Y 2 ρ:=actual_normalized_test_memLp hY
    refine (hH.norm.integrable_mul hYm.norm).mono' (hH.aestronglyMeasurable.inner hYm.aestronglyMeasurable) (ae_of_all _ fun x=>?_)
    simpa only [Real.norm_eq_abs,Pi.mul_apply] using abs_real_inner_le_norm (H x) (Y x)
  have hCi:Integrable (fun x:S=>⟪H x,C x⟫_ℝ) ρ:=hPair hCC
  have hφi:Integrable (fun x:S=>⟪H x,roundGradient φ x⟫_ℝ) ρ:=hPair (hGrad.comp continuous_subtypeVal)
  have hbi:Integrable (fun x:S=>b x*⟪H x,e⟫_ℝ) ρ:=((actual_normalized_test_memLp
    (hb.continuous.comp continuous_subtypeVal)):MemLp (fun x:S=>b x) 2 ρ).integrable_mul (hH.inner_const e)
  have hA:(fun x:S=>(-roundLaplacian b x)*⟪H x,e⟫_ℝ)=ᵐ[ρ]
      fun x:S=> -⟪H x,C x⟫_ℝ-⟪H x,roundGradient φ x⟫_ℝ-((n:ℝ)-1)*(b x*⟪H x,e⟫_ℝ):=by
    filter_upwards [hTan] with x hx
    have he:⟪H x,roundProjection (x:V) e⟫_ℝ=⟪H x,e⟫_ℝ:=by
      rw [roundProjection,inner_sub_right,real_inner_smul_right,real_inner_comm (x:V) (H x),hx,mul_zero,sub_zero]
    rw [hCeq x,inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,he]
    ring
  rw [integral_congr_ae hA]
  let F(x:S):ℝ:= -⟪H x,C x⟫_ℝ
  let J(x:S):ℝ:=⟪H x,roundGradient φ x⟫_ℝ
  let K(x:S):ℝ:=((n:ℝ)-1)*(b x*⟪H x,e⟫_ℝ)
  have hFi:Integrable F ρ:=hCi.neg
  have hJi:Integrable J ρ:=hφi
  have hKi:Integrable K ρ:=hbi.const_mul _
  change (∫x:S,F x-J x-K x∂ρ)=_
  have h1:(∫x:S,F x-J x-K x∂ρ)=(∫x:S,F x-J x∂ρ)-(∫x:S,K x∂ρ):=by
    simpa only [Pi.sub_apply] using integral_sub (hFi.sub hJi) hKi
  rw [h1,integral_sub hFi hJi]
  change (∫x:S,-⟪H x,C x⟫_ℝ∂ρ)-(∫x:S,⟪H x,roundGradient φ x⟫_ℝ∂ρ)-
    (∫x:S,((n:ℝ)-1)*(b x*⟪H x,e⟫_ℝ)∂ρ)=_
  rw [integral_neg,integral_const_mul]

end YauGap.Rotation
